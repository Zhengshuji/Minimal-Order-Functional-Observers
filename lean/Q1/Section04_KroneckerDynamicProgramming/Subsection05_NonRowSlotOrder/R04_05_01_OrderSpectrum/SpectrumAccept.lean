import Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.R04_05_01_OrderSpectrum.Spectrum
import Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.R04_05_01_OrderSpectrum.OrderConventions

/-!
# Order spectra and the dimension filters

These wrappers identify membership in the two interval-form order spectra with
the corresponding `acceptsDimension` predicates of `OrderConventions`.
-/

namespace Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.OrderSpectrum

theorem mem_fullOrderSpectrum_iff_acceptsDimension {r0 s0 κ p q : ℕ} {W : Finset ℕ}
    {fixedRowsOK fixedOutputsOK : Prop} (hW : ∀ w ∈ W, s0 ≤ w) (hκ : r0 ≤ κ + s0)
    (hrow : fixedRowsOK) :
    q ∈ fullOrderSpectrum r0 s0 κ W ↔
      ∃ w ∈ W, acceptsDimension .independentRows fixedRowsOK fixedOutputsOK
        r0 s0 w κ p q := by
  rw [mem_fullOrderSpectrum_iff hW hκ]
  constructor
  · rintro ⟨w, hw, hlo, hhi⟩
    refine ⟨w, hw, ?_⟩
    simp [acceptsDimension, hW w hw, hrow, hlo, hhi]
  · rintro ⟨w, hw, h⟩
    simp only [acceptsDimension] at h
    rcases h with ⟨_, hlo, _, hhi⟩
    exact ⟨w, hw, hlo, hhi⟩

theorem mem_ioOrderSpectrum_iff_acceptsDimension {r0 s0 κ c q : ℕ} {W : Finset ℕ}
    {fixedRowsOK fixedOutputsOK : Prop} (hW : ∀ w ∈ W, s0 ≤ w)
    (hκ : r0 + c ≤ κ + s0) (hc : ∀ w ∈ W, c ≤ w + κ) (hout : fixedOutputsOK) :
    q ∈ ioOrderSpectrum r0 s0 κ c W ↔
      ∃ w ∈ W, acceptsDimension .independentOutputs fixedRowsOK fixedOutputsOK
        r0 s0 w κ c q := by
  rw [mem_ioOrderSpectrum_iff hW hκ hc]
  constructor
  · rintro ⟨w, hw, hlo, hhi⟩
    refine ⟨w, hw, ?_⟩
    have hcw := hc w hw
    have hq : q + c ≤ w + κ := by omega
    simp [acceptsDimension, hW w hw, hout, hlo, hq]
  · rintro ⟨w, hw, h⟩
    simp only [acceptsDimension] at h
    rcases h with ⟨_, hlo, _, hq⟩
    have hcw := hc w hw
    exact ⟨w, hw, hlo, by omega⟩

end Q1.Section04_KroneckerDynamicProgramming.Subsection05_NonRowSlotOrder.OrderSpectrum
