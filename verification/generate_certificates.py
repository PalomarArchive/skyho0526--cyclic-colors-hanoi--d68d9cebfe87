"""Generate the Hanoi certificate data. Lean checks every emitted row independently."""

from heapq import heappop, heappush
from itertools import product
from pathlib import Path
import sys


TOWERS = range(9)
MASKS = list(product((-1, 0, 1, 2), repeat=3))


def allowed(mask, tower):
    peg, color = divmod(tower, 3)
    return mask[peg] in (-1, color)


def pin(mask, tower):
    peg, color = divmod(tower, 3)
    return mask[:peg] + (color,) + mask[peg + 1:]


def one_edges(mask):
    return [
        [(b, 1) for b in TOWERS if allowed(mask, a) and allowed(mask, b)
         and a // 3 != b // 3 and b % 3 == (a + 1) % 3]
        for a in TOWERS
    ]


def reduction_edges(mask, lower, z):
    edges = [[] for _ in range(81)]
    for a, b in product(TOWERS, repeat=2):
        pinned = pin(mask, a)
        if not (allowed(mask, a) and allowed(pinned, b)):
            continue
        outgoing = edges[9 * a + b]
        for destination in TOWERS:
            cost = lower(pinned, b, destination)
            if b != destination and cost is not None:
                outgoing.append((9 * a + destination, cost))
        for peg in range(3):
            c = 3 * peg + (a + 1) % 3
            if len({a // 3, b // 3, peg}) == 3 and allowed(mask, c):
                outgoing.append((9 * c + b, z))
    return edges


def trim(values, default):
    while values and values[-1] == default:
        values.pop()
    return values


def certificates(mask, edges, terminals):
    """Use Dijkstra to build a potential and reconstruct a walk to each finite terminal."""
    table = []
    rows = []
    for a, source in enumerate(terminals):
        if not allowed(mask, a):
            table.append([None] * 9)
            rows.append(([], []))
            continue
        distances = [None] * len(edges)
        parents = [None] * len(edges)
        distances[source] = 0
        queue = [(0, source)]
        while queue:
            cost, u = heappop(queue)
            if cost != distances[u]:
                continue
            for v, weight in edges[u]:
                candidate = cost + weight
                if distances[v] is None or candidate < distances[v]:
                    distances[v] = candidate
                    parents[v] = u
                    heappush(queue, (candidate, v))
        paths = []
        for target in terminals:
            middle = []
            if distances[target] is not None and target != source:
                parent = parents[target]
                while parent != source:
                    middle.append(parent)
                    parent = parents[parent]
            paths.append(middle[::-1])
        table.append([distances[t] if allowed(mask, b) else None for b, t in enumerate(terminals)])
        costs = [0 if d is None else d + 1 for d in distances]
        rows.append((trim(costs, 0), trim(paths, [])))
    return table, rows


def model(params, mask, a, b):
    if not (allowed(mask, a) and allowed(mask, b)):
        return None
    if a == b:
        return 0
    u, v, z = params
    p, c = divmod(a, 3)
    q, d = divmod(b, 3)
    delta = (d - c) % 3
    colors = [color for color in mask if color >= 0]
    if len(set(colors)) < len(colors):
        return None
    if (mask[p] == -1 and c in colors) or (mask[q] == -1 and d in colors):
        return None
    if mask[p] == mask[q] == -1:
        if p == q:
            return (0, 6 * u + 4 * v + 2 * z, 4 * u + 4 * v)[delta]
        return (5 * u + 4 * v + z, 6 * u + 4 * v - z, 4 * u + 4 * v + 3 * z)[delta]
    return (None, 6 * u + 4 * v - z, 8 * u + 6 * v - z)[delta]


def render_row(row):
    costs, paths = row
    if not costs and not paths:
        return "{}"
    path_field = f", paths := {paths}" if paths else ""
    return f"{{ costs := {costs}{path_field} }}"


def emit_data(name, results, visibility):
    parts = [f"{visibility}def {name} : Nat → List Row"]
    for i, mask in enumerate(MASKS):
        parts.append(f"  | {i} => [  -- {mask}")
        parts.extend(f"    {render_row(row)}," for row in results[mask][1])
        parts.append("  ]")
    parts.append("  | _ => []")
    return "\n".join(parts)


def emit_module(name, results, lower=None, z=None, expected=None):
    imports = ["DistanceCertificates"]
    if lower == "CertOne.certifiedMatrix":
        imports.append("CertOne")
    if lower == "CertTwo.certifiedMatrix":
        imports.append("CertTwo")
    is_one = lower is None
    check = "checkOne" if is_one else f"checkNext ({lower}) ({z})"
    matrix_fn = "oneMatrix" if is_one else "nextMatrix"
    checker = f"  {check} m (rows m)"
    if expected is not None:
        checker += f" &&\n  checkMatrix ({matrix_fn} rows) ({expected}) m"
    visibility = "" if expected is None else "private "
    row_data = emit_data("rowData", results, visibility)
    module = "module\n\n" + "\n".join(f"public import MathAgentOP.Hanoi.{dep}" for dep in imports)
    module += f"""

@[expose] public section

namespace CyclicHanoi.{name}

open DistanceCertificates

set_option maxRecDepth 16384
set_option maxHeartbeats 0

/- This data is generated by generate_certificates.py and checked below. -/
{row_data}

{visibility}def rows (m : MaskSpec) : List Row := rowData (maskIndex m)

private def check (m : MaskSpec) : Bool :=
{checker}

"""
    module += """private theorem checked : ∀ m, check m = true := by
  apply checkMaskSuffix_sound
  intro p q
  rcases p with _ | p <;> rcases q with _ | q
  · decide +kernel
  · fin_cases q <;> decide +kernel
  · fin_cases p <;> decide +kernel
  · fin_cases p <;> fin_cases q <;> decide +kernel

"""
    if is_one:
        module += """def certifiedMatrix : TowerMatrix := oneMatrix rows

theorem exactDistances : towerDistGraphOne = certifiedMatrix := one_sound rows checked
"""
    elif expected is None:
        module += f"""def certifiedMatrix : TowerMatrix := nextMatrix rows

theorem exactDistances : reduceDist ({lower}) ({z}) = certifiedMatrix :=
  next_sound _ _ rows checked
"""
    else:
        module += f"""theorem exactDistances : reduceDist ({lower}) ({z}) = {expected} := by
  calc
    _ = nextMatrix rows := next_sound _ _ rows (fun m => (Bool.and_eq_true_iff.mp (checked m)).1)
    _ = _ := matrix_sound _ _ (fun m => (Bool.and_eq_true_iff.mp (checked m)).2)
"""
    return module + f"\nend CyclicHanoi.{name}\n"


def main(destination):
    stages = []
    one = {mask: certificates(mask, one_edges(mask), list(TOWERS)) for mask in MASKS}
    stages.append(("CertOne", one))
    terminals = [10 * a for a in TOWERS]
    two = {
        mask: certificates(mask, reduction_edges(mask, lambda f, a, b: one[f][0][a][b], 1), terminals)
        for mask in MASKS
    }
    stages.append(("CertTwo", two, "CertOne.certifiedMatrix", "1"))
    three = {
        mask: certificates(mask, reduction_edges(mask, lambda f, a, b: two[f][0][a][b], 1), terminals)
        for mask in MASKS
    }
    stages.append(("CertThree", three, "CertTwo.certifiedMatrix", "1", "modelMatrix (rays 0)"))
    specs = [((2, 1, 1), "rays 0"), ((2, 1, 0), "rays 1"), ((4, 1, 0), "rays 2"),
             ((8, 3, 1), "raySum")]
    for name, ((u, v, z), param) in zip(("CertRay0", "CertRay1", "CertRay2", "CertRaySum"), specs):
        test = {
            mask: certificates(mask, reduction_edges(mask, lambda f, a, b: model((u, v, z), f, a, b), z),
                               terminals)
            for mask in MASKS
        }
        for mask, a, b in product(MASKS, TOWERS, TOWERS):
            assert test[mask][0][a][b] == model((2 * (u + v), u, z), mask, a, b)
        stages.append((name, test, f"modelMatrix ({param})", f"({param}).z",
                       f"modelMatrix (paramStep ({param}))"))
    for mask, a, b in product(MASKS, TOWERS, TOWERS):
        assert three[mask][0][a][b] == model((2, 1, 1), mask, a, b)
    for args in stages:
        (destination / f"{args[0]}.lean").write_text(emit_module(*args))


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent)
