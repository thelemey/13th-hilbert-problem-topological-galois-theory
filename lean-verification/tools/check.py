"""Run from a checkout containing notes/septic and lean-verification."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT.parent / "notes" / "septic"


def check(*args):
    print("+", *args, flush=True)
    subprocess.run(args, cwd=ROOT, check=True)


def validate():
    plan = (ROOT / "PLAN.md").read_text(encoding="utf-8")
    for path in sorted(SRC.glob("*.tex")):
        row = f"| [{path.name[:2]}](../notes/septic/{path.name}) |"
        if plan.count(row) != 1:
            sys.exit(f"Review the plan for {path.name}")
    for ext in ("*.py", "*.cpp"):
        for path in SRC.glob(ext):
            if f"`{path.name}`" not in plan:
                sys.exit(f"Missing program in plan: {path.name}")
    modules = sorted((ROOT / "Septic").rglob("*.lean"))
    umbrella = (ROOT / "Septic.lean").read_text(encoding="utf-8").splitlines()
    count = 0
    for path in modules:
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        if f"import {module}" not in umbrella:
            sys.exit(f"Not explicitly imported by Septic.lean: {module}")
        code = path.read_text(encoding="utf-8")
        count += len(re.findall(r"^theorem\s+", code, re.MULTILINE))
    print(f"{len(modules)} modules, {count} explicit public theorem declarations", flush=True)


if __name__ == "__main__":
    check(sys.executable, "tools/index.py")
    validate()
    check("lake", "build")
    check("lake", "env", "lean", "Audit.lean")
