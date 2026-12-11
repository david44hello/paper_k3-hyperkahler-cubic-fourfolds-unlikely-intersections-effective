# Bounded integral representatives of rational intertwiner lines

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_k3-hyperkahler-cubic-fourfolds-unlikely-intersections-effective).

Suppose a nonzero rational matrix with a positive multiplier spans the
entire solution space of a bounded integral intertwining system. For a
specified nonzero entry of the integral form, the selected theorem constructs
a bounded integral representative with a bounded positive integer multiplier.
It does not assume a nonsingular form or assert invertibility.

The [proof guide](WHAT_TO_READ.md) gives both bounds and the exact hypotheses.

## How to verify

Install Lean through elan, Python 3, ripgrep and GNU Coreutils. From this
directory run

```sh
bash scripts/check.sh
```

The command checks the frozen inputs, builds the project and audits the
library. The expected final line is

```text
Verified 29 named axiom reports, including 1 compared declaration.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
