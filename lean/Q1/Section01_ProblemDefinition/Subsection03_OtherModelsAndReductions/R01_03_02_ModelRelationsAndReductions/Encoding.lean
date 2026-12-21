import Mathlib
import Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.R01_03_02_ModelRelationsAndReductions.BitLength
import Q1.Tools.Complexity.PrefixBlock

/-!
`Q1/Section01_ProblemDefinition/Subsection03_OtherModelsAndReductions/R01_03_02_ModelRelationsAndReductions/Encoding.lean`

01.03.02 的有限字母表编码层（第一步）：用 `Γ'` 中的 `bit`、`comma`、`ket`
编码自然数、有理数与有理矩阵。当前只实现基础字段和解析辅助；实例级的完整
编码交换律与机器时间证书仍将在后续文件中给出。

字段约定：
* `natBits n = Nat.bits n` 映射到 `Γ'.bit`，长度等于 `n.size`；
* 每个自然数字段以 `Γ'.comma` 结尾（`fieldNat`）；
* 有理数字段依次是符号、绝对分子、分母三个字段；
* 当前不使用 `Γ'.ket` 作为数据字符，留给顶层前缀块分隔符。
-/

namespace Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions

open Computability
open Matrix
open scoped BigOperators
open Q1.Section01_ProblemDefinition.Subsection01_OriginalProblem.InputEncoding
open Q1.Tools.Complexity

/-- 自然数的二进制位（最低位在前），映射到 `Γ'` 的 `bit` 字符。 -/
def natBits (n : ℕ) : List Γ' :=
  (Nat.bits n).map Γ'.bit

/-- 以 `comma` 结尾的自然数字段。 -/
def fieldNat (n : ℕ) : List Γ' :=
  natBits n ++ [Γ'.comma]

/-- 从最低位在前的一段布尔串恢复自然数。 -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofBits bs

/-- 去掉第一个 `comma` 前的字段，并返回剩余输入。 -/
def takeField : List Γ' → List Γ' × List Γ'
  | [] => ([], [])
  | x :: xs =>
      if x = Γ'.comma then ([], xs)
      else
        let q := takeField xs
        (x :: q.1, q.2)

/-- 数据字段中不出现顶层块分隔符 `ket`。 -/
theorem ket_not_mem_natBits (n : ℕ) : Γ'.ket ∉ natBits n := by
  simp [natBits]

theorem ket_not_mem_fieldNat (n : ℕ) : Γ'.ket ∉ fieldNat n := by
  simp [fieldNat, ket_not_mem_natBits]

/-- 字段内部不出现 `comma` 以外的字段分隔符，因此 `takeField` 可以正确分割。 -/
theorem comma_not_mem_natBits (n : ℕ) : Γ'.comma ∉ natBits n := by
  simp [natBits]

/-- 对不含 `comma` 的字段，`takeField` 恰好取到下一个 `comma` 前。 -/
theorem takeField_append_comma (xs rest : List Γ') (h : Γ'.comma ∉ xs) :
    takeField (xs ++ Γ'.comma :: rest) = (xs, rest) := by
  induction xs with
  | nil =>
      simp [takeField]
  | cons a as ih =>
      have ha : a ≠ Γ'.comma := by
        intro hEq
        exact h (by simp [hEq])
      have has : Γ'.comma ∉ as := by
        intro hMem
        exact h (by simp [hMem])
      simp [takeField, ha, ih has]

/-- `fieldNat n` 后接任意剩余字符串时，`takeField` 返回 `natBits n` 和剩余部分。 -/
theorem takeField_fieldNat (n : ℕ) (rest : List Γ') :
    takeField (fieldNat n ++ rest) = (natBits n, rest) := by
  unfold fieldNat
  rw [List.append_assoc]
  exact takeField_append_comma (natBits n) rest (comma_not_mem_natBits n)

/-- `Nat.bits` 的零和一位情形。 -/
theorem nat_bits_zero : Nat.bits 0 = [] := by
  unfold Nat.bits
  exact Nat.binaryRec_zero _ _

theorem nat_bits_one : Nat.bits 1 = [true] := by
  unfold Nat.bits
  rw [Nat.binaryRec_one]

/-- 对非零 `n`，二进制位递归关系成立。 -/
theorem nat_bits_bit_of_ne_zero (b : Bool) (n : ℕ) (hn : n ≠ 0) :
    Nat.bits (Nat.bit b n) = b :: Nat.bits n := by
  unfold Nat.bits
  rw [Nat.binaryRec_eq b n (Or.inr (by intro h; exact absurd h hn))]

/-- 对非零 `n`，`Nat.size` 增加一位。 -/
theorem nat_size_bit_of_ne_zero (b : Bool) (n : ℕ) (hn : n ≠ 0) :
    Nat.size (Nat.bit b n) = Nat.size n + 1 := by
  unfold Nat.size
  rw [Nat.binaryRec_eq b n (Or.inr (by intro h; exact absurd h hn))]

/-- `Nat.bits` 的长度恰为 `Nat.size`。 -/
theorem length_natBits (n : ℕ) : (natBits n).length = n.size := by
  induction n using Nat.binaryRec with
  | zero =>
      simp [natBits, nat_bits_zero]
  | bit b n ih =>
      by_cases hn : n = 0
      · subst n
        cases b <;> simp [natBits, nat_bits_zero, nat_bits_one, Nat.bit, Nat.size]
      · rw [natBits, nat_bits_bit_of_ne_zero b n hn]
        simp only [List.length_map, List.length_cons]
        have hlen : n.bits.length = n.size := by
          simpa [natBits] using ih
        rw [hlen, nat_size_bit_of_ne_zero b n hn]

/-- `Nat.bits` 与 `ofBits` 互逆。 -/
theorem ofBits_bits (n : ℕ) : ofBits (Nat.bits n) = n := by
  induction n using Nat.binaryRec with
  | zero =>
      rw [nat_bits_zero]
      rfl
  | bit b n ih =>
      by_cases hn : n = 0
      · subst n
        cases b <;> simp [nat_bits_zero, nat_bits_one, ofBits, Nat.bit]
      · rw [nat_bits_bit_of_ne_zero b n hn]
        cases b
        · simp [ofBits, ih, Nat.bit]
        · simp [ofBits, ih, Nat.bit]
          omega

/-- 自然数字段的长度：位长加字段分隔符。 -/
theorem length_fieldNat (n : ℕ) : (fieldNat n).length = n.size + 1 := by
  simp [fieldNat, length_natBits]

/-- 有理数的符号字段：负数记 `1`，否则记 `0`。 -/
def negFlag (q : ℚ) : ℕ :=
  if q.num < 0 then 1 else 0

/-- 有理数的三段编码：符号、绝对分子、分母。 -/
def ratFields (q : ℚ) : List Γ' :=
  fieldNat (negFlag q) ++ fieldNat q.num.natAbs ++ fieldNat q.den

/-- 从 `Γ'` 位串还原自然数。 -/
def decodeNatBits (l : List Γ') : ℕ :=
  ofBits (l.map sectionΓ'Bool)

@[simp] theorem sectionΓ'Bool_bit (b : Bool) : sectionΓ'Bool (Γ'.bit b) = b := rfl

/-- 将 `natBits` 映射回布尔位串不会改变位串。 -/
theorem map_sectionΓ'Bool_natBits (l : List Bool) :
    List.map sectionΓ'Bool (List.map Γ'.bit l) = l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      cases b <;> simp [ih]

/-- `decodeNatBits` 与 `natBits` 互逆。 -/
theorem decodeNatBits_natBits (n : ℕ) :
    decodeNatBits (natBits n) = n := by
  unfold decodeNatBits natBits
  rw [map_sectionΓ'Bool_natBits, ofBits_bits]

/-- 有理数的三段编码长度不超过 `bitsRat q + 4`。 -/
theorem length_ratFields_le (q : ℚ) :
    (ratFields q).length ≤ bitsRat q + 4 := by
  unfold ratFields
  rw [List.length_append, List.length_append,
    length_fieldNat, length_fieldNat, length_fieldNat]
  have hsign : (negFlag q).size ≤ 1 := by
    unfold negFlag
    split_ifs <;> simp
  unfold bitsRat bitsInt
  omega

/-- 解析三个自然数字段，得到符号、绝对分子与分母。 -/
def decodeRatFields (l : List Γ') : ℚ × List Γ' :=
  let p₁ := takeField l
  let p₂ := takeField p₁.2
  let p₃ := takeField p₂.2
  let sign := decodeNatBits p₁.1
  let mag := decodeNatBits p₂.1
  let den := decodeNatBits p₃.1
  let z : ℤ := if sign = 0 then (mag : ℤ) else -(mag : ℤ)
  (((z : ℚ) / (den : ℚ)), p₃.2)

/-- 在编码串后接任意剩余部分时，有理数字段解析回到原有理数和剩余部分。 -/
theorem decodeRatFields_ratFields (q : ℚ) (rest : List Γ') :
    decodeRatFields (ratFields q ++ rest) = (q, rest) := by
  have hsign : decodeNatBits (natBits (negFlag q)) = negFlag q :=
    decodeNatBits_natBits _
  have hmag : decodeNatBits (natBits q.num.natAbs) = q.num.natAbs :=
    decodeNatBits_natBits _
  have hden : decodeNatBits (natBits q.den) = q.den :=
    decodeNatBits_natBits _
  have hz : (if negFlag q = 0 then ((q.num.natAbs : ℕ) : ℤ)
      else -((q.num.natAbs : ℕ) : ℤ)) = q.num := by
    by_cases hneg : q.num < 0
    · have hflag : negFlag q = 1 := by simp [negFlag, hneg]
      have hnonpos : q.num ≤ 0 := le_of_lt hneg
      have h := Int.ofNat_natAbs_of_nonpos hnonpos
      have hmain : -((q.num.natAbs : ℕ) : ℤ) = q.num := by
        rw [h]
        ring
      simpa [hflag] using hmain
    · have hflag : negFlag q = 0 := by simp [negFlag, hneg]
      simpa [hflag] using (Int.natAbs_of_nonneg (le_of_not_gt hneg))
  have hzRat : (((if negFlag q = 0 then ((q.num.natAbs : ℕ) : ℤ)
      else -((q.num.natAbs : ℕ) : ℤ)) : ℤ) : ℚ) = (q.num : ℚ) := by
    exact_mod_cast hz
  dsimp [ratFields, decodeRatFields]
  simp only [List.append_assoc]
  rw [takeField_fieldNat, takeField_fieldNat, takeField_fieldNat]
  dsimp
  rw [hsign, hmag, hden]
  rw [hzRat, Rat.num_div_den]

/-- 按指标顺序编码一行。 -/
def encodeRowFields : (n : ℕ) → (Fin n → ℚ) → List Γ'
  | 0, _ => []
  | k + 1, row => ratFields (row 0) ++ encodeRowFields k (fun i => row i.succ)

/-- 解析一行，返回剩余输入。 -/
def decodeRowFields : (n : ℕ) → List Γ' → (Fin n → ℚ) × List Γ'
  | 0, l => (fun i => Fin.elim0 i, l)
  | k + 1, l =>
      let p := decodeRatFields l
      let q := decodeRowFields k p.2
      (Fin.cons p.1 q.1, q.2)

theorem decodeRowFields_encodeRowFields : ∀ (n : ℕ) (row : Fin n → ℚ) (rest : List Γ'),
    decodeRowFields n (encodeRowFields n row ++ rest) = (row, rest) := by
  intro n
  induction n with
  | zero =>
      intro row rest
      simp only [encodeRowFields, decodeRowFields, List.nil_append]
      congr 1
      funext i
      exact Fin.elim0 i
  | succ k ih =>
      intro row rest
      simp only [encodeRowFields, decodeRowFields, List.append_assoc]
      rw [decodeRatFields_ratFields]
      rw [ih (fun i => row i.succ) rest]
      congr 1
      exact Fin.cons_self_tail row

/-- 按行优先顺序编码有理矩阵。 -/
def encodeMatrixFields : (m n : ℕ) → Matrix (Fin m) (Fin n) ℚ → List Γ'
  | 0, _, _ => []
  | k + 1, n, M =>
      encodeRowFields n (M 0) ++
        encodeMatrixFields k n (fun i j => M i.succ j)

/-- 按行优先顺序解析有理矩阵，返回剩余输入。 -/
def decodeMatrixFields : (m n : ℕ) → List Γ' →
    Matrix (Fin m) (Fin n) ℚ × List Γ'
  | 0, _, l => (fun i => Fin.elim0 i, l)
  | k + 1, n, l =>
      let p := decodeRowFields n l
      let q := decodeMatrixFields k n p.2
      (Fin.cons p.1 (fun i => q.1 i), q.2)

/-- 一行的编码长度不超过该行总位长加每项固定的分隔开销。 -/
theorem length_encodeRowFields_le : ∀ (n : ℕ) (row : Fin n → ℚ),
    (encodeRowFields n row).length ≤
      (∑ j : Fin n, bitsRat (row j)) + 4 * n := by
  intro n
  induction n with
  | zero =>
      intro row
      simp [encodeRowFields]
  | succ k ih =>
      intro row
      rw [encodeRowFields]
      simp only [List.length_append]
      have hhead := length_ratFields_le (row 0)
      have htail := ih (fun i => row i.succ)
      have hsum : (∑ j : Fin (k + 1), bitsRat (row j)) =
          bitsRat (row 0) + ∑ j : Fin k, bitsRat (row (j.succ)) := by
        rw [Fin.sum_univ_succ]
      omega

/-- 矩阵按行优先编码的长度不超过总位长加每个元素的固定分隔开销。 -/
theorem length_encodeMatrixFields_le :
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℚ),
      (encodeMatrixFields m n M).length ≤
        (∑ i : Fin m, ∑ j : Fin n, bitsRat (M i j)) + 4 * (m * n) := by
  intro m
  induction m with
  | zero =>
      intro n M
      simp [encodeMatrixFields]
  | succ k ih =>
      intro n M
      rw [encodeMatrixFields]
      simp only [List.length_append]
      have hrow := length_encodeRowFields_le n (M 0)
      have htail := ih n (fun i j => M i.succ j)
      have hsum : (∑ i : Fin (k + 1), ∑ j : Fin n, bitsRat (M i j)) =
          (∑ j : Fin n, bitsRat (M 0 j)) +
            ∑ i : Fin k, ∑ j : Fin n, bitsRat (M i.succ j) := by
        rw [Fin.sum_univ_succ]
      have hmul : 4 * ((k + 1) * n) = 4 * (k * n) + 4 * n := by ring
      rw [hsum, hmul]
      omega

theorem decodeMatrixFields_encodeMatrixFields :
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℚ) (rest : List Γ'),
      decodeMatrixFields m n (encodeMatrixFields m n M ++ rest) = (M, rest) := by
  intro m
  induction m with
  | zero =>
      intro n M rest
      simp only [encodeMatrixFields, decodeMatrixFields, List.nil_append]
      congr 1
      funext i
      exact Fin.elim0 i
  | succ k ih =>
      intro n M rest
      simp only [encodeMatrixFields, decodeMatrixFields, List.append_assoc]
      rw [decodeRowFields_encodeRowFields]
      rw [ih n (fun i j => M i.succ j) rest]
      congr 1
      exact Fin.cons_self_tail M

/-- 自然数、有理数编码中不出现顶层块分隔符 `ket`。 -/
theorem ket_not_mem_ratFields (q : ℚ) : Γ'.ket ∉ ratFields q := by
  simp [ratFields, ket_not_mem_fieldNat]

theorem ket_not_mem_encodeRowFields : ∀ (n : ℕ) (row : Fin n → ℚ),
    Γ'.ket ∉ encodeRowFields n row
  | 0, _ => by simp [encodeRowFields]
  | k + 1, row => by
      simp [encodeRowFields, ket_not_mem_ratFields,
        ket_not_mem_encodeRowFields k]

theorem ket_not_mem_encodeMatrixFields : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℚ),
    Γ'.ket ∉ encodeMatrixFields m n M
  | 0, _, _ => by simp [encodeMatrixFields]
  | k + 1, n, M => by
      rw [encodeMatrixFields]
      simp [ket_not_mem_encodeRowFields,
        ket_not_mem_encodeMatrixFields k n (fun i j => M i.succ j)]

/-- 实例头部的三个维度字段。 -/
def encodeHeader (n p r0 : ℕ) : List Γ' :=
  fieldNat n ++ fieldNat p ++ fieldNat r0

/-- 固定行块实例的前缀块：维度头与 `C` 的编码（不含顶层 `ket`）。 -/
def encodePrefix (n p r0 : ℕ) (C : Matrix (Fin p) (Fin n) ℚ) : List Γ' :=
  encodeHeader n p r0 ++ encodeMatrixFields p n C

/-- 实例后缀：`A` 与 `L₀` 的编码。 -/
def encodeTail {n r0 : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (L0 : Matrix (Fin r0) (Fin n) ℚ) : List Γ' :=
  encodeMatrixFields n n A ++ encodeMatrixFields r0 n L0

theorem ket_not_mem_encodeHeader (n p r0 : ℕ) : Γ'.ket ∉ encodeHeader n p r0 := by
  simp [encodeHeader, ket_not_mem_fieldNat]

theorem ket_not_mem_encodePrefix {n p r0 : ℕ}
    (C : Matrix (Fin p) (Fin n) ℚ) : Γ'.ket ∉ encodePrefix n p r0 C := by
  simp [encodePrefix, ket_not_mem_encodeHeader, ket_not_mem_encodeMatrixFields]

theorem ket_not_mem_encodeTail {n r0 : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (L0 : Matrix (Fin r0) (Fin n) ℚ) : Γ'.ket ∉ encodeTail A L0 := by
  simp [encodeTail, ket_not_mem_encodeMatrixFields]

/-- 输出独立有理实例的编码：`C` 尾部前缀块、`ket`、`A` 与 `L₀`。 -/
def encodeRatIOData {n p r0 : ℕ} (D : RatSystemData n p r0) : List Γ' :=
  encodePrefix n p r0 D.C ++ [Γ'.ket] ++ encodeTail D.A D.L0

/-- 固定行块 `[L₀;C]` 有理实例的编码：把同一个前缀块写两次。 -/
def encodeRatFullData {n p r0 : ℕ} (D : RatSystemData n p (r0 + p)) : List Γ' :=
  let D0 := ratUnstackData D
  encodePrefix n p r0 D0.C ++ [Γ'.ket] ++
    encodePrefix n p r0 D0.C ++ [Γ'.ket] ++ encodeTail D0.A D0.L0

theorem encodeRatFullData_ratStackData {n p r0 : ℕ} (D : RatSystemData n p r0) :
    encodeRatFullData (ratStackData D) =
      encodePrefix n p r0 D.C ++ [Γ'.ket] ++
        encodePrefix n p r0 D.C ++ [Γ'.ket] ++ encodeTail D.A D.L0 := by
  simp [encodeRatFullData, ratUnstackData_stackData]

/-- 目标实例编码可以拆成“一个前缀块 + 源实例编码”。 -/
theorem encodeRatFullData_eq_prefix_append_io {n p r0 : ℕ}
    (D : RatSystemData n p (r0 + p)) :
    encodeRatFullData D =
      (encodePrefix n p r0 D.C ++ [Γ'.ket]) ++
        encodeRatIOData (ratUnstackData D) := by
  simp [encodeRatFullData, encodeRatIOData, ratUnstackData]

theorem decodeMatrixFields_encodeMatrixFields_nil (m n : ℕ)
    (M : Matrix (Fin m) (Fin n) ℚ) :
    decodeMatrixFields m n (encodeMatrixFields m n M) = (M, []) := by
  simpa using decodeMatrixFields_encodeMatrixFields m n M []

/-- 以固定维度解码 io 实例编码，返回实例数据与剩余字符串。 -/
def decodeRatIOData (n p r0 : ℕ) (l : List Γ') : RatSystemData n p r0 × List Γ' :=
  let l₁ := List.drop (encodeHeader n p r0).length l
  let qC := decodeMatrixFields p n l₁
  match qC.2 with
  | Γ'.ket :: rest =>
      let qA := decodeMatrixFields n n rest
      let qL := decodeMatrixFields r0 n qA.2
      (⟨qA.1, qC.1, qL.1⟩, qL.2)
  | _ =>
      (⟨fun _ _ => 0, qC.1, fun _ _ => 0⟩, qC.2)

theorem decodeRatIOData_encodeRatIOData {n p r0 : ℕ} (D : RatSystemData n p r0) :
    decodeRatIOData n p r0 (encodeRatIOData D) = (D, []) := by
  cases D with
  | mk A C L0 =>
      simp [decodeRatIOData, encodeRatIOData, encodePrefix, encodeTail,
        List.append_assoc, List.drop_append_length,
        decodeMatrixFields_encodeMatrixFields,
        decodeMatrixFields_encodeMatrixFields_nil]

theorem decodeRatIOData_encodeRatIOData_append {n p r0 : ℕ}
    (D : RatSystemData n p r0) (rest : List Γ') :
    decodeRatIOData n p r0 (encodeRatIOData D ++ rest) = (D, rest) := by
  cases D with
  | mk A C L0 =>
      simp [decodeRatIOData, encodeRatIOData, encodePrefix, encodeTail,
        List.append_assoc, List.drop_append_length,
        decodeMatrixFields_encodeMatrixFields,
        decodeMatrixFields_encodeMatrixFields_nil]

/-- 解码 `[L₀;C]` 型编码的前缀，再把源实例编码解码后堆叠回目标数据。 -/
def decodeRatFullDataRaw (n p r0 : ℕ) (l : List Γ') :
    RatSystemData n p (r0 + p) × List Γ' :=
  let l₁ := List.drop (encodeHeader n p r0).length l
  let qC := decodeMatrixFields p n l₁
  match qC.2 with
  | Γ'.ket :: rest =>
      let qS := decodeRatIOData n p r0 rest
      (ratStackData qS.1, qS.2)
  | _ =>
      (ratStackData ⟨fun _ _ => 0, qC.1, fun _ _ => 0⟩, qC.2)

theorem decodeRatFullDataRaw_encodeRatFullData_append {n p r0 : ℕ}
    (D : RatSystemData n p (r0 + p))
    (hD : D = ratStackData (ratUnstackData D)) (rest : List Γ') :
    decodeRatFullDataRaw n p r0 (encodeRatFullData D ++ rest) = (D, rest) := by
  have hcode : encodeRatFullData D ++ rest =
      (encodePrefix n p r0 D.C ++ [Γ'.ket]) ++
        (encodeRatIOData (ratUnstackData D) ++ rest) := by
    simp [encodeRatFullData, encodeRatIOData, ratUnstackData, List.append_assoc]
  rw [hcode]
  have hout : ratStackData (ratUnstackData D) = D := hD.symm
  simp [decodeRatFullDataRaw, encodePrefix, List.append_assoc,
    List.drop_append_length, decodeMatrixFields_encodeMatrixFields,
    decodeRatIOData_encodeRatIOData_append, hout]

theorem encodeRatIOData_injective {n p r0 : ℕ} :
    Function.Injective (fun D : RatSystemData n p r0 => encodeRatIOData D) := by
  intro D₁ D₂ h
  have h' := congrArg (decodeRatIOData n p r0) h
  simp only [decodeRatIOData_encodeRatIOData] at h'
  exact (Prod.mk.inj h').1

theorem nat_size_le_self (n : ℕ) : n.size ≤ n := by
  rw [Nat.size_le]
  exact Nat.lt_two_pow_self

/-- 矩阵元素个数不超过其总位长（每项至少占一位）。 -/
theorem mul_le_bitsMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    m * n ≤ bitsMatrix M := by
  classical
  unfold bitsMatrix
  calc
    m * n = ∑ _i : Fin m, ∑ _j : Fin n, (1 : ℕ) := by
      simp [Finset.sum_const, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, bitsRat (M i j) := by
      refine Finset.sum_le_sum ?_
      intro i _
      refine Finset.sum_le_sum ?_
      intro j _
      exact one_le_bitsRat (M i j)

/-- 维度头部的编码长度是 `O(n)`。 -/
theorem length_encodeHeader_le {n p r0 : ℕ} (hn : 0 < n) (hp : p ≤ n) (hr0 : r0 ≤ n) :
    (encodeHeader n p r0).length ≤ 3 * n + 3 := by
  unfold encodeHeader
  rw [List.length_append, List.length_append,
    length_fieldNat, length_fieldNat, length_fieldNat]
  have hn' : n.size ≤ n := nat_size_le_self n
  have hp' : p.size ≤ n := (Nat.size_le_size hp).trans hn'
  have hr0' : r0.size ≤ n := (Nat.size_le_size hr0).trans hn'
  omega

/-- `A,L₀` 后缀的编码长度估计。 -/
theorem length_encodeTail_le {n r0 : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (L0 : Matrix (Fin r0) (Fin n) ℚ) :
    (encodeTail A L0).length ≤
      bitsMatrix A + bitsMatrix L0 + 4 * (n * n) + 4 * (r0 * n) := by
  unfold encodeTail
  rw [List.length_append]
  have hA : (encodeMatrixFields n n A).length ≤ bitsMatrix A + 4 * (n * n) := by
    simpa [bitsMatrix] using length_encodeMatrixFields_le n n A
  have hL : (encodeMatrixFields r0 n L0).length ≤
      bitsMatrix L0 + 4 * (r0 * n) := by
    simpa [bitsMatrix] using length_encodeMatrixFields_le r0 n L0
  omega

/-- 前缀块的编码长度估计。 -/
theorem length_encodePrefix_le {n p r0 : ℕ} (hn : 0 < n) (hp : p ≤ n) (hr0 : r0 ≤ n)
    (C : Matrix (Fin p) (Fin n) ℚ) :
    (encodePrefix n p r0 C).length ≤
      3 * n + 3 + bitsMatrix C + 4 * (p * n) := by
  unfold encodePrefix
  rw [List.length_append]
  have hH := length_encodeHeader_le (p := p) (r0 := r0) hn hp hr0
  have hC : (encodeMatrixFields p n C).length ≤ bitsMatrix C + 4 * (p * n) := by
    simpa [bitsMatrix] using length_encodeMatrixFields_le p n C
  omega

/-- 输出独立有理实例的编码长度由输入总位长多项式控制（这里实际为线性界）。 -/
theorem length_encodeRatIOData_le {n p r0 : ℕ} (hn : 0 < n) (hp : p ≤ n) (hr0 : r0 ≤ n)
    (D : RatSystemData n p r0) :
    (encodeRatIOData D).length ≤ 16 * D.inputBits + 4 := by
  have hP := length_encodePrefix_le (n := n) (p := p) (r0 := r0) hn hp hr0 D.C
  have hT : (encodeTail D.A D.L0).length ≤
      bitsMatrix D.A + bitsMatrix D.L0 + 4 * (n * n) + 4 * (r0 * n) :=
    length_encodeTail_le D.A D.L0
  have hraw : (encodeRatIOData D).length ≤
      D.inputBits + 3 * n + 4 + 4 * (n * n) + 4 * (p * n) + 4 * (r0 * n) := by
    unfold encodeRatIOData
    rw [List.length_append, List.length_append, List.length_singleton]
    unfold RatSystemData.inputBits inputBits
    omega
  have hn1 : 1 ≤ n := hn
  have hn_le_sq : n ≤ n * n := by
    simpa using Nat.mul_le_mul_left n hn1
  have hsq_le : n * n ≤ bitsMatrix D.A := mul_le_bitsMatrix D.A
  have hA_le : bitsMatrix D.A ≤ D.inputBits := by
    unfold RatSystemData.inputBits inputBits
    omega
  have hsq_input : n * n ≤ D.inputBits := le_trans hsq_le hA_le
  have h3n : 3 * n ≤ 3 * (n * n) := Nat.mul_le_mul_left 3 hn_le_sq
  have hpn : p * n ≤ n * n := Nat.mul_le_mul_right n hp
  have hrn : r0 * n ≤ n * n := Nat.mul_le_mul_right n hr0
  have h4pn : 4 * (p * n) ≤ 4 * (n * n) := Nat.mul_le_mul_left 4 hpn
  have h4rn : 4 * (r0 * n) ≤ 4 * (n * n) := Nat.mul_le_mul_left 4 hrn
  have h15 : 15 * (n * n) ≤ 15 * D.inputBits :=
    Nat.mul_le_mul_left 15 hsq_input
  calc
    (encodeRatIOData D).length ≤
        D.inputBits + 3 * n + 4 + 4 * (n * n) + 4 * (p * n) + 4 * (r0 * n) := hraw
    _ ≤ D.inputBits + 3 * (n * n) + 4 + 4 * (n * n) + 4 * (n * n) + 4 * (n * n) := by
      omega
    _ = D.inputBits + 15 * (n * n) + 4 := by ring
    _ ≤ D.inputBits + 15 * D.inputBits + 4 := by omega
    _ = 16 * D.inputBits + 4 := by ring

/-- 固定行块有理实例的编码长度同样由目标输入总位长线性控制。 -/
theorem length_encodeRatFullData_le {n p r0 : ℕ} (hn : 0 < n) (hp : p ≤ n) (hr0 : r0 ≤ n)
    (D : RatSystemData n p (r0 + p)) :
    (encodeRatFullData D).length ≤ 32 * D.inputBits + 9 := by
  have hS := length_encodeRatIOData_le (n := n) (p := p) (r0 := r0) hn hp hr0
    (ratUnstackData D)
  have hlen : (encodeRatFullData D).length =
      (encodePrefix n p r0 D.C).length + 1 +
        (encodeRatIOData (ratUnstackData D)).length := by
    rw [encodeRatFullData_eq_prefix_append_io]
    simp [List.length_append, Nat.add_assoc]
    omega
  have hprefix : (encodePrefix n p r0 D.C).length + 1 ≤
      (encodeRatIOData (ratUnstackData D)).length := by
    have hC : (ratUnstackData D).C = D.C := rfl
    simp [encodeRatIOData, hC, List.length_append]
  have hun : (ratUnstackData D).inputBits ≤ D.inputBits :=
    inputBits_ratUnstackData_le D
  calc
    (encodeRatFullData D).length =
        (encodePrefix n p r0 D.C).length + 1 +
          (encodeRatIOData (ratUnstackData D)).length := hlen
    _ ≤ 2 * (encodeRatIOData (ratUnstackData D)).length := by omega
    _ ≤ 2 * (16 * (ratUnstackData D).inputBits + 4) := by
      exact Nat.mul_le_mul_left 2 hS
    _ = 32 * (ratUnstackData D).inputBits + 8 := by ring
    _ ≤ 32 * D.inputBits + 8 := by omega
    _ ≤ 32 * D.inputBits + 9 := by omega

end Q1.Section01_ProblemDefinition.Subsection03_OtherModelsAndReductions.ModelRelationsAndReductions
