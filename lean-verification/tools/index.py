"""Generate or check the source inventory. Uses only Python's standard library."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT.parent / "notes" / "septic"
INDEX = ROOT / "INDEX.md"
HEAD = re.compile(r"\\note\{(\d+)\}\{.*?\}\{(.*)\}")
ITEM = re.compile(r"\\(section\*?|lead|source)\{")
LABEL = re.compile(r"Теорема|Лемма|Предложение|Следствие|Утверждение|Критерий|"
                   r"Обобщение|Пример|Контрпример")
# The source grammar here is that of notes/septic, not arbitrary LaTeX.


def anchor(line, name, title):
    return f"[{title}](../notes/septic/{name}#L{line})"


def parse(path):
    raw = path.read_text(encoding="utf-8")
    head = HEAD.search(raw)
    if not head or not path.name.startswith(head[1] + "-"):
        raise ValueError(f"{path}: expected numbered note")
    lines = raw.splitlines()
    start = lines.index(r"\begin{document}")
    end = lines.index(r"\end{document}")
    sections, leads, refs, labels = [], 0, 0, 0
    numbered = 0
    for nr, line in enumerate(lines[start + 1:end], start + 2):
        for item in ITEM.finditer(line):
            kind = item[1]
            title = line[item.end():].split("}", 1)[0].rstrip(".")
            if kind.startswith("section"):
                if "{" in title or "}" not in line[item.end():]:
                    raise ValueError(f"{path}:{nr}: inspect heading")
                if kind == "section":
                    numbered += 1
                prefix = f"§{numbered} " if kind == "section" else ""
                sections.append([prefix + anchor(nr, path.name, title)])
            elif kind == "lead":
                leads += 1
                if LABEL.match(title):
                    labels += 1
                    sections[-1].append(anchor(nr, path.name, title))
            else:
                refs += 1
    if not sections:
        raise ValueError(f"{path}: no sections")
    body = [f"## {head[1]} · {head[2]}", "",
            f"[{path.name}](../notes/septic/{path.name}) · "
            f"`\\lead` × {leads} · `\\source` × {refs}", ""]
    for heading, *names in sections:
        body.append(f"- {heading}" + (" — " + ", ".join(names) if names else ""))
    return body + [""], [numbered, leads, labels, refs, len(sections) - numbered]


def generate():
    notes = sorted(SRC.glob("*.tex"))
    programs = sorted([*SRC.glob("*.py"), *SRC.glob("*.cpp")])
    if not notes:
        raise ValueError(f"no TeX files in {SRC}")
    totals = [0] * 5
    pages = []
    for path in notes:
        lines, counts = parse(path)
        totals = [a + b for a, b in zip(totals, counts)]
        pages.extend(lines)
    data = ["# Указатель исходных текстов", "",
            "См. [план и статус доказательств](PLAN.md). "
            "Указатель создаёт `python3 tools/index.py --write`.", "",
            f"Записок — {len(notes)}, нумерованных разделов — {totals[0]}, без номера — {totals[4]}, "
            f"выделенных абзацев `\\lead` — {totals[1]}, из них с метками результатов "
            f"или примеров — {totals[2]}. Библиографических записей `\\source` — {totals[3]}. "
            f"Вспомогательных программ — {len(programs)}.", "",
            "Ссылки ведут к строкам TeX. Отдельно показаны метки, начинающиеся со слов "
            "«Теорема», «Лемма», «Предложение», «Следствие», «Утверждение», «Критерий», "
            "«Обобщение», «Пример», «Контрпример». Некоторые результаты изложены внутри "
            "разделов без такой метки, особенно в 39. Число меток не измеряет "
            "полноту формализации.", "", *pages, "## Контрольные суммы исходников", "",
            "SHA-256 для файлов с переводом строк LF. PDF считаются представлениями "
            "тех же записок. При изменении исходника пересмотрите относящиеся к нему "
            "формулировки в плане и в Lean перед обновлением указателя.", "",
            "| Файл | SHA-256 |", "| --- | --- |"]
    for path in notes + programs:
        digest = sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        data.append(f"| [{path.name}](../notes/septic/{path.name}) | `{digest}` |")
    return "\n".join(data) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate INDEX.md")
    args = parser.parse_args()
    expected = generate()
    if args.write:
        INDEX.write_bytes(expected.encode("utf-8"))
    elif not INDEX.exists() or INDEX.read_text(encoding="utf-8") != expected:
        sys.exit("INDEX.md is stale. Review source changes, then run tools/index.py --write.")
    print(expected.splitlines()[4])
