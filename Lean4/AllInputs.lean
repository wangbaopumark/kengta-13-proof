import GateProof
import Maximum
open Keng
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Keng.Packed

-- Span states the exact interval checked. Joins demand equal endpoints.
def Span (b : Table) (n start stop : Nat) : Prop :=
  ∀ i, start ≤ i → i < stop → ∃ k, check b n i k = true

theorem join {b : Table} {n i j k : Nat} (x : Span b n i j) (y : Span b n j k) :
    Span b n i k := by
  intro m lo hi
  by_cases h : m < j
  · exact x m lo h
  · exact y m (by omega) hi

theorem verified {b : Table} {n start stop : Nat} (ks : List Nat)
    (h : (series b n start ks && (start + ks.length == stop)) = true) :
    Span b n start stop := by
  rw [Bool.and_eq_true,beq_iff_eq] at h
  induction ks generalizing start with
  | nil =>
    intro i lo hi
    have e : start = stop := h.2
    exact False.elim (Nat.not_lt_of_le lo (e.symm ▸ hi))
  | cons k ks ih =>
    intro i lo hi
    have run := (Bool.and_eq_true _ _).mp (show
      (check b n start k && series b n start.succ ks) = true from h.1)
    have hs : start.succ + ks.length = stop := (Nat.succ_add _ _).trans h.2
    rcases Nat.eq_or_lt_of_le lo with e|e
    · subst i; exact ⟨k,run.1⟩
    · exact ih ⟨run.2,hs⟩ i e hi

theorem all_inputs {b : Table} {n : Nat} (root : 1 < n)
    (init : dominates (pool b 1) startRow = true) (sp : Span b n 0 n) :
    Envelope (inPool (pool b) n) := by
  have pos : 0 < n := by omega
  have row : ∀ r, inPool (pool b) n r → ∃ f, Priced r (totals r.area) = true ∧
      ∀ s ∈ requests r (totals r.area) f, Protected (inPool (pool b) n) s := by
    rintro _ ⟨i,h,rfl⟩
    obtain ⟨k,ok⟩ := sp i (Nat.zero_le i) h
    have hr : inPool (pool b) n (pool b i) := ⟨i,h,rfl⟩
    simp only [check,sumFast_eq,Bool.and_eq_true] at ok
    obtain ⟨price,bills⟩ := ok
    split at bills
    · exact ⟨true,price,precise_ok pos hr ⟨k,bills⟩⟩
    · rename_i h0
      simp at h0
      exact ⟨false,price,uncovered pos hr h0.2 _ _ bills⟩
  refine ⟨⟨_,⟨1,root,rfl⟩,dominates_ok init⟩,?_,?_,?_,?_,?_⟩
  · intro r hr a
    obtain ⟨_,h,_⟩ := row r hr
    exact price_ok h a
  · intro r hr v a
    obtain ⟨_,_,h⟩ := row r hr
    exact h _ (red_request v a)
  · intro r hr p w v a
    obtain ⟨_,_,h⟩ := row r hr
    exact h _ (dig_request w v a)
  · intro r hr p w v a
    obtain ⟨_,_,h⟩ := row r hr
    exact h _ (bomb_request w v a)
  · intro r hr p w v a j lo hi pay
    obtain ⟨f,_,h⟩ := row r hr
    obtain ⟨s,m,c⟩ := combat_request (f:=f) w v a lo hi pay
    obtain ⟨u,hu,d⟩ := h s m
    exact ⟨u,hu,d.trans c⟩

theorem kernelRule {b : Table} {n : Nat} (root : 1 < n)
    (init : dominates (pool b 1) startRow = true) (sp : Span b n 0 n) :
    Maximum :=
  ⟨attainedA, attainedB,upper (all_inputs root init sp)⟩
#print axioms verified
#print axioms kernelRule

end Keng.Packed
