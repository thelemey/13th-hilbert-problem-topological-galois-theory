// Optional independent check of the data in HasseCycleData.lean.
// This does not run Lean. No third-party packages are used.
import { readFileSync } from 'node:fs'

function checkCycles(source) {
  function check(ok, label) {
    if (!ok) throw new Error(label)
  }
  function mod(n) {
    check(Number.isSafeInteger(n), "integer overflow")
    return ((n % 17) + 17) % 17
  }
  function trim(a) {
    const b = a.map(mod)
    while (b.length && !b[b.length - 1]) b.pop()
    return b
  }
  const eq = (a, b) => String(trim(a)) === String(trim(b))
  const plus = (a, b) => trim(Array.from({ length: Math.max(a.length, b.length) },
    (_, i) => (a[i] ?? 0) + (b[i] ?? 0)))
  function mul(a, b) {
    const out = Array(a.length + b.length).fill(0)
    a.forEach((v, i) => b.forEach((w, j) => { out[i + j] += v * w }))
    return trim(out)
  }
  function rem(a, b) {
    a = trim(a)
    check(b.length > 0 && b.at(-1) !== 0, "zero divisor")
    let inv = 1
    while (mod(inv * b.at(-1)) !== 1) inv++
    while (a.length >= b.length) {
      const offset = a.length - b.length
      const factor = mod(a.at(-1) * inv)
      b.forEach((c, i) => { a[i + offset] -= c * factor })
      a = trim(a)
    }
    return a
  }
  function gcdDegree(a, b) {
    while (b.length) [a, b] = [b, rem(a, b)]
    return a.length - 1
  }
  const X = [0, 1]
  function frob(a) {
    const b = Array(a.length * 17).fill(0)
    a.forEach((v, i) => { b[17 * i] = v })
    return trim(b)
  }
  const parse = s => JSON.parse(s.replaceAll('⟨', '[').replaceAll('⟩', ']'))
  const entries = new Map()
  for (const [, id, data] of source.matchAll(/^def orbit(\d+) : Orbit :=\s*([^]*?⟩)$/gm)) {
    const [lower, first, q, links] = parse(data)
    const p = lower.concat(1)
    check(!entries.has(id) && lower.length === links.length + 1, 'orbit ' + id)
    check(eq(frob(X), plus(first, mul(q, p))), 'start ' + id)
    let u = first
    for (const [w, v, next, quotient] of links) {
      const inverse = mul(plus(u, [0, -1]), w)
      check(eq(inverse, plus([1], mul(v, p))), 'inverse ' + id)
      const composed = u.reduceRight((s, c) => plus([c], mul(s, first)), [])
      check(eq(composed, plus(next, mul(quotient, p))), 'step ' + id)
      u = next
    }
    check(eq(u, X), 'closure ' + id)
    entries.set(id, p)
  }
  check(entries.size === 41, 'factor count')
  const rows = [...source.matchAll(/^  \| (\d+|_) => (⟨\[orbit.*⟩)$/gm)]
  check(rows.length === 18, 'row count')
  const seen = new Set()
  const table = []
  for (const [t, [, key, data]] of rows.entries()) {
    check(key === (t === 17 ? '_' : String(t)), 'row order')
    const [indices, w, q] = parse(data.replaceAll('orbit', ''))
    const factors = indices.map(i => {
      seen.add(i)
      return entries.get(String(i))
    })
    const h = t === 11 ? [2, 1] : t === 12 ? [8, 1] : [1]
    const f = t === 17 ? [0, 1, 0, 0, 0, 0, 0, 1] : [1, t ** 6, t, t, 0, 0, 0, 1]
    const r = factors.reduce(mul, [1])
    check(eq(f, mul(mul(h, h), r)), 'product ' + t)
    const dr = r.slice(1).map((v, i) => v * (i + 1))
    check(eq(mul(mul(dr, h), w), plus([1], mul(q, r))), 'separation ' + t)
    const lengths = factors.map(p => p.length - 1)
    let y = X
    for (let d = 1; d <= 7; d++) {
      y = rem(frob(y), r)
      const count = gcdDegree(r, plus(y, [0, -1]))
      const expected = lengths.reduce((n, m) => n + (d % m === 0 ? m : 0), 0)
      check(count === expected, 'fixed points ' + t + ', power ' + d)
    }
    const parts = h.length === 2 ? [[1, 1], [2]] : [[]]
    let c2 = 0, c4 = 0
    for (const part of parts) {
      const a = lengths.concat(part)
      const m = a.filter(d => d === 1).length
      const s = m + 2 * a.filter(d => d === 2).length
      const chi = ((m - 1) ** 2 - s + 1) / 2
      const other = (-1) ** (7 - a.length) * chi
      // Coefficients through degree four of the exterior character polynomial.
      const co = [1, -1, 1, -1, 1]
      for (const d of a)
        for (let j = 4; j >= d; --j) co[j] -= (-1) ** d * co[j - d]
      check(chi === co[2] && other === co[4], 'characters ' + t)
      c2 += chi / parts.length
      c4 += other / parts.length
    }
    check(Number.isInteger(c2) && Number.isInteger(c4), 'inertia ' + t)
    table.push({t, lengths, c2, c4})
  }
  check(seen.size === entries.size, 'unused factor')
  const sums = table.reduce(([u, v], r) => [u - r.c2, v - r.c4], [0, 0])
  check(sums[0] === 4 && sums[1] === 8, 'trace totals')
  return {factors: entries.size, table, sums}
}

const data = readFileSync(new URL('../Septic/HasseCycleData.lean', import.meta.url), 'utf8')
console.log(JSON.stringify(checkCycles(data), null, 2))
