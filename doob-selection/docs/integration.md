# Integration boundary

## What is proved and checked

The isolated library root `DoobSelection.lean` imports the full theorem and its
proof dependencies without importing the production Agafonov project. It is
checked under the fixed Lean/Mathlib pin and the 3 GiB per-call budget.

The optional `DoobSelection.CoreCompatibility` imports the actual unchanged
production `Agafonov.StreamExistence` and the isolated stream model, and proves
exact run, selection, Produces, and InfiniteOutput equivalences. Its check uses
3 GiB.

The optional `DoobSelection.AgafonovTheorem` imports both the compatibility
adapter and the full measure theorem. It proves the completed-measurable-set
partial bound and a.e.-infinite preservation for the production Selector.
Because this combines a non-module production import with the measure library,
its bounded check uses the separately authorized 4 GiB ceiling. The 3 GiB
attempt aborts at import with `lean::memory_exception`, exit 134; the 4 GiB
check exits 0 with a clean standard-axiom audit.

## What did not change

No production Lean files, existing umbrella, source PDFs, translated documents,
Mathlib source, or toolchain pins were modified.

The model replicas are deliberately distinct module names under DoobSelection.
They must not be copied over the production Selector, Stream, or
StreamExistence. Removing their module/public wrappers and reversing their
namespace/import renaming recovers the original source bodies byte-for-byte.
`verification/semantics-compatibility.txt` records the original hashes and
successful normalized comparisons.

## Supported publication choices

- Keep this directory as its own small subproject, with its supplied pinned
  lakefile and standalone `DoobSelection` root
- Or add the distinct DoobSelection modules/library to the parent project

Either choice leaves the production selector modules untouched. A production
umbrella import or Lake target change is a separate integration edit that must
be checked after it is made. The proof of the optional combined adapter theorem
is verified here; a complete parent-project rebuild after adding a new library
or changing its root has not been performed by this stage.

The source-only bundle includes no `.lake`, dependency symlinks, old namespace
staging attempts, `.olean` binaries, or failed probe files. All final logs are
from the isolated names and the actual production compatibility imports.
