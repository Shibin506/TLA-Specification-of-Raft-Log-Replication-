#!/usr/bin/env python3
"""Turn a TLC counterexample (dumped as JSON) into a short Markdown table.

    scripts/tlc.sh raft3_buggy -dumpTrace json trace.json
    python3 scripts/trace_table.py trace.json

One row per step: the action, then each server's role, term, log and commit
index, and the ghost `committed` set. Log entries print as term:value.
"""
import json
import sys

ROLE = {"Leader": "**L**", "Candidate": "C", "Follower": "F"}


def server_cell(s, st):
    log = " ".join(f"{e['term']}:{e['val']}" for e in st["log"][s]) or "·"
    return f"{ROLE[st['state'][s]]} t{st['currentTerm'][s]} `[{log}]` c{st['commitIndex'][s]}"


def main(path):
    steps = json.load(open(path))["counterexample"]["action"]
    states = [steps[0][0][1]] + [step[2][1] for step in steps]
    actions = ["Init"] + [
        f"{step[1]['name']}({', '.join(step[1]['context'][p] if isinstance(step[1]['context'][p], str) else str(step[1]['context'][p]) for p in step[1].get('parameters', []))})"
        for step in steps
    ]
    servers = sorted(states[0]["state"])
    print("| # | step | " + " | ".join(servers) + " | committed (index = term:value) |")
    print("|--:|---|" + "---|" * len(servers) + "---|")
    for n, (action, st) in enumerate(zip(actions, states), start=1):
        committed = sorted(st["committed"], key=lambda c: (c["index"], c["term"]))
        comm = ", ".join(
            f"#{c['index']} = {c['entry']['term']}:{c['entry']['val']} (by t{c['term']} leader)"
            for c in committed
        ) or "–"
        cells = " | ".join(server_cell(s, st) for s in servers)
        print(f"| {n} | `{action}` | {cells} | {comm} |")
    print(
        "\nEach server cell: role (**L** leader, C candidate, F follower), current term, "
        "log as `[term:value ...]`, commit index."
    )


if __name__ == "__main__":
    main(sys.argv[1])
