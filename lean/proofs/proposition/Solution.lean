import Target
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.ProdSigma

abbrev SunQuarticCounts.Pair := Nat × Nat
abbrev SunQuarticCounts.Quad := Nat × Nat × Nat × Nat

def SunQuarticCounts.score (p : SunQuarticCounts.Pair) : Nat := p.1 ^ 4 + p.2 ^ 2

def SunQuarticCounts.left : List SunQuarticCounts.Pair :=
  ((List.range 4) ×ˢ (List.range 11)).filter fun p => decide (SunQuarticCounts.score p ≤ 100)

def SunQuarticCounts.right : List SunQuarticCounts.Pair :=
  ((List.range 8) ×ˢ (List.range 51)).filter fun p =>
    decide (SunQuarticCounts.score p ≤ 2500 ∧ SunQuarticCounts.score p % 25 = 0)

def SunQuarticCounts.combine (p : SunQuarticCounts.Pair × SunQuarticCounts.Pair) : SunQuarticCounts.Quad :=
  (p.1.1, p.1.2, p.2.1, p.2.2)

theorem SunQuarticCounts.combine_injective : Function.Injective SunQuarticCounts.combine := by
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ h
  simp only [SunQuarticCounts.combine, Prod.mk.injEq] at h ⊢
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

def SunQuarticCounts.entries (n : Nat) : List SunQuarticCounts.Quad :=
  ((SunQuarticCounts.left ×ˢ SunQuarticCounts.right).filter fun p => decide (25 * n = 25 * SunQuarticCounts.score p.1 + SunQuarticCounts.score p.2)).map SunQuarticCounts.combine

theorem SunQuarticCounts.entries_nodup (n : Nat) : (SunQuarticCounts.entries n).Nodup := by
  apply List.Nodup.map SunQuarticCounts.combine_injective
  apply List.Nodup.filter
  exact List.Nodup.product
    (List.Nodup.filter _ (List.Nodup.product List.nodup_range List.nodup_range))
    (List.Nodup.filter _ (List.Nodup.product List.nodup_range List.nodup_range))

theorem SunQuarticCounts.mem_entries {n : Nat} (hn : n ≤ 100) (t : SunQuarticCounts.Quad) :
    t ∈ SunQuarticCounts.entries n ↔ sunQuarticPair n t := by
  rcases t with ⟨a, b, c, d⟩
  constructor
  · intro h
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp h
    have same : p = ((a,b),(c,d)) := SunQuarticCounts.combine_injective eq
    subst p
    simpa only [sunQuarticPair, SunQuarticCounts.score, Nat.add_assoc] using of_decide_eq_true (List.mem_filter.mp hp).2
  · intro h
    change 25 * n = 25 * (a ^ 4 + b ^ 2) + c ^ 4 + d ^ 2 at h
    have l : a ^ 4 + b ^ 2 ≤ 100 := by omega
    have r : c ^ 4 + d ^ 2 ≤ 2500 := by omega
    have divisibility : (c ^ 4 + d ^ 2) % 25 = 0 := by omega
    have ha : a < 4 := by
      by_contra! large
      have hp := Nat.pow_le_pow_left large 4
      omega
    have hb : b < 11 := by
      by_contra! large
      have hp := Nat.pow_le_pow_left large 2
      omega
    have hc : c < 8 := by
      by_contra! large
      have hp := Nat.pow_le_pow_left large 4
      omega
    have hd : d < 51 := by
      by_contra! large
      have hp := Nat.pow_le_pow_left large 2
      omega
    refine List.mem_map.mpr ⟨((a,b), (c,d)), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · simp only [SunQuarticCounts.left, SunQuarticCounts.right, List.mem_product, List.mem_filter, List.mem_range,
        SunQuarticCounts.score]
      exact ⟨⟨⟨ha, hb⟩, decide_eq_true l⟩, ⟨⟨hc, hd⟩, decide_eq_true ⟨r, divisibility⟩⟩⟩
    · apply decide_eq_true
      simpa only [SunQuarticCounts.score, Nat.add_assoc] using h

def SunQuarticCounts.counts : List Nat :=
  [1,4,6,4,3,5,4,1,1,4,8,7,2,4,6,2,4,12,13,6,7,9,4,1,2,11,19,11,2,10,10,
   2,6,12,12,9,11,9,8,4,3,16,18,7,1,13,10,1,4,7,17,15,11,11,10,2,4,12,
   11,9,4,13,12,5,3,15,25,10,10,12,8,3,4,9,17,17,4,14,16,3,5,20,20,14,13,
   12,14,4,3,12,30,22,3,12,13,4,4,16,24,20,11]

theorem SunQuarticCounts.entries_length :
    ∀ i : Fin SunQuarticCounts.counts.length, (SunQuarticCounts.entries i.val).length = SunQuarticCounts.counts.get i := by
  decide +kernel

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ i : Fin SunQuarticCounts.counts.length,
    sunExact i.val (SunQuarticCounts.counts.get i)
  intro i
  have size : SunQuarticCounts.counts.length = 101 := by decide
  have bounded : i.val ≤ 100 := by have h := i.isLt; omega
  exact ⟨SunQuarticCounts.entries i.val, SunQuarticCounts.entries_nodup i.val,
    SunQuarticCounts.entries_length i, SunQuarticCounts.mem_entries bounded⟩
