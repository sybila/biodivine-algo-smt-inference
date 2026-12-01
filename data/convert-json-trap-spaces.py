"""Convert the legacy JSON trap spaces of an `.aeon` model to the native annotations.

    #! trap : ts : {"a": 0, "b": [0, "*"]}
    #! perturbed : p : trap : ts2 : {"a": 1}

becomes

    #! space : declare : ts
    #! comparison : equal : `#ts/a` : 0 :
    #! comparison : in : `#ts/b` : `{0, *}` :
    #! space : trap_space : ts :
    #! space : declare : ts2
    #! comparison : equal : `#ts2/a` : 1 :
    #! perturbed : p : space : trap_space : ts2 :

Both JSON forms are read, plain and escaped as #`...`#. A variable that allows all three values
gets no line (every space is non-empty anyway). Every other line is copied unchanged.

Usage: python3 convert-json-trap-spaces.py <model.aeon> [> converted.aeon]
"""

import json
import re
import sys

TRAP = re.compile(r"^#!\s*(?:perturbed\s*:\s*(\w+)\s*:\s*)?trap\s*:\s*(\w+)\s*:\s*(.*)$")
ORDER = ["0", "1", "*"]


def convert(space, perturbation, values):
    lines = [f"#! space : declare : {space}"]
    for variable, value in values.items():
        allowed = {str(it) for it in (value if isinstance(value, list) else [value])}
        if not allowed or not allowed <= set(ORDER):
            sys.exit(f"`trap : {space}`: `{variable}` must be 0, 1, \"*\", or a non-empty list of them")
        allowed = sorted(allowed, key=ORDER.index)
        if len(allowed) == 1:
            value = allowed[0] if allowed[0] != "*" else "`*`"
            lines.append(f"#! comparison : equal : `#{space}/{variable}` : {value} :")
        elif len(allowed) == 2:
            lines.append(f"#! comparison : in : `#{space}/{variable}` : `{{{', '.join(allowed)}}}` :")
    prefix = f"#! perturbed : {perturbation} : " if perturbation else "#! "
    lines.append(f"{prefix}space : trap_space : {space} :")
    return lines


def main(path):
    # Printed only at the end, so that an error leaves no partial output.
    output = []
    with open(path, encoding="utf-8") as file:
        for number, line in enumerate(file.read().splitlines(), start=1):
            match = TRAP.match(line.strip())
            if not match:
                output.append(line)
                continue
            perturbation, space, value = match.groups()
            if value.startswith("#`") and value.endswith("`#"):
                value = value[2:-2]
            try:
                values = json.loads(value)
            except json.JSONDecodeError as error:
                sys.exit(f"line {number}: `trap : {space}` is not a JSON object: {error.msg}")
            if not isinstance(values, dict):
                sys.exit(f"line {number}: `trap : {space}` is not a JSON object")
            output.extend(convert(space, perturbation, values))
    print("\n".join(output))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    main(sys.argv[1])
