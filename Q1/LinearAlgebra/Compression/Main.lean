import Q1.LinearAlgebra.Compression.Definitions
import Q1.LinearAlgebra.Compression.Statements
import Q1.LinearAlgebra.Compression.Internal.Data
import Q1.LinearAlgebra.Compression.Internal.GeneralizedInverse
import Q1.LinearAlgebra.Compression.Proofs.Stack
import Q1.LinearAlgebra.Compression.Proofs.Algebraic
import Q1.LinearAlgebra.Compression.Proofs.Spectral
import Q1.LinearAlgebra.Compression.Proofs.Lifting
import Q1.LinearAlgebra.Compression.Proofs.Inverse
import Q1.LinearAlgebra.Compression.Proofs.Nonunique

/-!
# 02.01.01 压缩判据

定义见 `Definitions.lean`，独立命题见 `Statements.lean`。
一般域秩恒等式在 `Proofs/Stack.lean`；复域压缩判据在
`Proofs/Algebraic.lean`、`Proofs/Spectral.lean`；提升与内逆恢复在
`Proofs/Lifting.lean`、`Proofs/Inverse.lean`。内逆存在性由
`Internal/GeneralizedInverse.lean` 证明（非独立验收目标）。
-/
