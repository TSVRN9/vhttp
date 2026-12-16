# declassify-binary.sh counted only the named call form

Defect: `scripts/declassify-binary.sh` matched a call to `crypto::ct::declassify::<T>` only as a relocation against that
name. When a codegen unit holds both the instance and its caller, rustc/LLVM relocates against the section symbol
`.text._RINvNtCs<h>_6crypto2ct10declassify<T>EB<n>_` (the v0 mangling of the same instance). The gate then reported
`p256_ecdsa_sign has 4 declassify sites but 2 calls` although all 4 calls were present.

How it escaped: DECL-KEEP built the gate against one unit partition, where every instance sat in the other unit. SHA-BLK
changed fn counts per unit, which moved the partition, and the second form appeared.

Class: a gate that reads object code by one spelling of a symbol, while the spelling depends on a layout the source does not
control. Closed by reading both spellings. The gate's second check (the whole object holds exactly one call per declassify
row) still fails on a call that is neither form, so a call lost to the optimiser still fails.
