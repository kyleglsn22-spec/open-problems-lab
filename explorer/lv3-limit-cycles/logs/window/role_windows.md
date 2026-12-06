| Remaining pair | Newcomer N | Web | Can cycle forever? | Window (cycle) | Robust window (min density >= 5%) |
| --- | --- | --- | --- | --- | --- |
| no link | N competes A; N eats B | `path_C_eats` | FOREVER | 1.10% | 0.25% |
| no link | N eats A; N competes B | `path_C_eats` | FOREVER | 1.10% | 0.25% |
| no link | N competes A; N is eaten by B | `path_C_eaten` | FOREVER | 0.89% | 0.34% |
| no link | N is eaten by A; N competes B | `path_C_eaten` | FOREVER | 0.89% | 0.34% |
| no link | N eats A; N mutualist B | `path_M_eats` | RUNAWAY | 0.00% | 0.00% |
| no link | N is eaten by A; N mutualist B | `path_M_eaten` | RUNAWAY | 0.00% | 0.00% |
| no link | N mutualist A; N eats B | `path_M_eats` | RUNAWAY | 0.00% | 0.00% |
| no link | N mutualist A; N is eaten by B | `path_M_eaten` | RUNAWAY | 0.00% | 0.00% |
| competitors | N eats A; N is eaten by B | `tri07` | FOREVER | 6.59% | 1.37% |
| competitors | N is eaten by A; N eats B | `tri07` | FOREVER | 6.59% | 1.37% |
| competitors | N is eaten by A; N mutualist B | `tri04` | FOREVER | 1.38% | 0.19% |
| competitors | N mutualist A; N is eaten by B | `tri04` | FOREVER | 1.38% | 0.19% |
| competitors | N is eaten by A; N none B | `path_C_eats` | FOREVER | 1.10% | 0.25% |
| competitors | N none A; N is eaten by B | `path_C_eats` | FOREVER | 1.10% | 0.25% |
| competitors | N competes A; N eats B | `tri02` | FOREVER | 1.00% | 0.17% |
| competitors | N competes A; N is eaten by B | `tri02` | FOREVER | 1.00% | 0.17% |
| competitors | N eats A; N competes B | `tri02` | FOREVER | 1.00% | 0.17% |
| competitors | N is eaten by A; N competes B | `tri02` | FOREVER | 1.00% | 0.17% |
| competitors | N eats A; N none B | `path_C_eaten` | FOREVER | 0.89% | 0.34% |
| competitors | N none A; N eats B | `path_C_eaten` | FOREVER | 0.89% | 0.34% |
| competitors | N eats A; N mutualist B | `tri05` | FOREVER | 0.80% | 0.32% |
| competitors | N mutualist A; N eats B | `tri05` | FOREVER | 0.80% | 0.32% |
| competitors | N mutualist A; N mutualist B | `tri03` | FOREVER | 0.48% | 0.09% |
| competitors | N competes A; N competes B | `tri00` | FOREVER | 0.19% | 0.03% |
| competitors | N is eaten by A; N is eaten by B | `tri06` | FOREVER | 0.15% | 0.05% |
| competitors | N eats A; N eats B | `tri08` | FOREVER | 0.13% | 0.11% |
| mutualists | N competes A; N eats B | `tri04` | FOREVER | 1.38% | 0.19% |
| mutualists | N eats A; N competes B | `tri04` | FOREVER | 1.38% | 0.19% |
| mutualists | N is eaten by A; N is eaten by B | `tri11` | FOREVER | 1.04% | 0.29% |
| mutualists | N eats A; N eats B | `tri13` | FOREVER | 0.91% | 0.21% |
| mutualists | N competes A; N is eaten by B | `tri05` | FOREVER | 0.80% | 0.32% |
| mutualists | N is eaten by A; N competes B | `tri05` | FOREVER | 0.80% | 0.32% |
| mutualists | N competes A; N mutualist B | `tri03` | FOREVER | 0.48% | 0.09% |
| mutualists | N mutualist A; N competes B | `tri03` | FOREVER | 0.48% | 0.09% |
| mutualists | N eats A; N mutualist B | `tri10` | FOREVER | 0.16% | 0.03% |
| mutualists | N is eaten by A; N mutualist B | `tri10` | FOREVER | 0.16% | 0.03% |
| mutualists | N mutualist A; N eats B | `tri10` | FOREVER | 0.16% | 0.03% |
| mutualists | N mutualist A; N is eaten by B | `tri10` | FOREVER | 0.16% | 0.03% |
| mutualists | N eats A; N is eaten by B | `tri12` | RUNAWAY | 0.00% | 0.00% |
| mutualists | N eats A; N none B | `path_M_eaten` | RUNAWAY | 0.00% | 0.00% |
| mutualists | N is eaten by A; N eats B | `tri12` | RUNAWAY | 0.00% | 0.00% |
| mutualists | N is eaten by A; N none B | `path_M_eats` | RUNAWAY | 0.00% | 0.00% |
| mutualists | N none A; N eats B | `path_M_eaten` | RUNAWAY | 0.00% | 0.00% |
| mutualists | N none A; N is eaten by B | `path_M_eats` | RUNAWAY | 0.00% | 0.00% |
| A eats B | N competes A; N is eaten by B | `tri07` | FOREVER | 6.59% | 1.37% |
| A eats B | N eats A; N competes B | `tri07` | FOREVER | 6.59% | 1.37% |
| A eats B | N eats A; N eats B | `tri14` | FOREVER | 2.48% | 0.58% |
| A eats B | N is eaten by A; N eats B | `tri14` | FOREVER | 2.48% | 0.58% |
| A eats B | N is eaten by A; N is eaten by B | `tri14` | FOREVER | 2.48% | 0.58% |
| A eats B | N eats A; N is eaten by B | `tri15` | FOREVER | 1.66% | 0.27% |
| A eats B | N competes A; N mutualist B | `tri04` | FOREVER | 1.38% | 0.19% |
| A eats B | N competes A; N none B | `path_C_eats` | FOREVER | 1.10% | 0.25% |
| A eats B | N mutualist A; N eats B | `tri11` | FOREVER | 1.04% | 0.29% |
| A eats B | N competes A; N competes B | `tri02` | FOREVER | 1.00% | 0.17% |
| A eats B | N is eaten by A; N mutualist B | `tri13` | FOREVER | 0.91% | 0.21% |
| A eats B | N none A; N competes B | `path_C_eaten` | FOREVER | 0.89% | 0.34% |
| A eats B | N mutualist A; N competes B | `tri05` | FOREVER | 0.80% | 0.32% |
| A eats B | N mutualist A; N mutualist B | `tri10` | FOREVER | 0.16% | 0.03% |
| A eats B | N competes A; N eats B | `tri06` | FOREVER | 0.15% | 0.05% |
| A eats B | N is eaten by A; N competes B | `tri08` | FOREVER | 0.13% | 0.11% |
| A eats B | N eats A; N mutualist B | `tri12` | RUNAWAY | 0.00% | 0.00% |
| A eats B | N mutualist A; N is eaten by B | `tri12` | RUNAWAY | 0.00% | 0.00% |
| A eats B | N mutualist A; N none B | `path_M_eats` | RUNAWAY | 0.00% | 0.00% |
| A eats B | N none A; N mutualist B | `path_M_eaten` | RUNAWAY | 0.00% | 0.00% |
