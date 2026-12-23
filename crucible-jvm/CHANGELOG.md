# next

* Add support for GHC 9.12 (at 9.12.2) and bump from 9.10.1 to 9.10.3.
* Fix a bug in which arrays created by `newarray`, `anewarray`, or
  `multianewarray` were given the runtime type of their elements, causing
  `instanceof` and `checkcast` to return incorrect results (#1938).

# 0.2.1 -- 2025-11-09

* Store debugger state in the Crucible personality.

# 0.2 -- 2024-02-05

* Change `jvmOverride_def` in `Lang.Crucible.JVM.Overrides` to use a
  `TypedOverride`.
