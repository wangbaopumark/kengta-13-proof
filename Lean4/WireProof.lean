import Circuit
open Keng
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384
namespace Keng.Packed

-- The continuation only passes around untrusted addresses. Success of
-- a composed test implies success and coverage for every constituent.
def Passes (q : Run) := ∃ k, q k = true
def Justifies (P : Row → Prop) (xs : List Row) (u : Act) : Prop :=
  ∀ next, Passes (u next) → Passes next ∧ ∀ x ∈ xs, Protected P x
variable {a : Pool} {n : Nat} {r s : Row} {P : Row → Prop}

theorem fold_ok {α : Type} {xs : List α} {issues : α → List Row} {test : α → Act}
    (step : ∀ p ∈ xs, Justifies P (issues p) (test p)) :
    Justifies P (xs.flatMap issues) (fun next => xs.foldr test next) := by
  induction xs with
  | nil =>
    intro next h
    exact ⟨h, by simp⟩
  | cons x xs ih =>
    intro next h
    obtain ⟨rest,safe⟩ := step x List.mem_cons_self _ h
    obtain ⟨done,suffix⟩ := ih (fun p e => step p (List.mem_cons_of_mem _ e)) next rest
    refine ⟨done,?_⟩
    rw [List.flatMap_cons]
    intro r hr
    exact (List.mem_append.mp hr).elim (safe _) (suffix _)

theorem direct_ok (pos : 0 < n) (a : Pool) (s : Row) :
    Justifies (inPool a n) [s] (direct a n s) := by
  rintro next ⟨k,h⟩
  unfold direct at h
  split at h
  · rw [Bool.and_eq_true] at h
    refine ⟨⟨k,h.2⟩,?_⟩
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨_,⟨0,pos,rfl⟩,dominates_ok h.1⟩
  · simp only [Bool.and_eq_true,Nat.blt_eq] at h
    refine ⟨⟨_,h.2⟩,?_⟩
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨_,⟨_,h.1.1,rfl⟩,dominates_ok h.1.2⟩

theorem demand_ok (pos : 0 < n) (hr : inPool a n r) (s : Row) :
    Justifies (inPool a n) [s] (demand a n r s) := by
  rintro next ⟨k,h⟩
  unfold demand at h
  split at h
  · rename_i c
    refine ⟨⟨k,h⟩,?_⟩
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨r,hr,dominates_ok c⟩
  · exact direct_ok pos a s next ⟨k,h⟩

theorem precise_ok (pos : 0 < n) (hr : inPool a n r) {xs : List Row}
    (h : Passes (precise a n r xs)) : ∀ s ∈ xs, Protected (inPool a n) s := by
  have w := fold_ok (xs:=xs) (test:=demand a n r) (issues:=fun x => [x])
    (fun x _ => demand_ok pos hr x) (fun _ => true) h
  intro s hs
  exact w.2 s (List.mem_flatMap.mpr ⟨s,hs,List.mem_singleton_self _⟩)

theorem empty_ok (P : Row → Prop) : Justifies P [] (fun next => next) := by
  intro next h
  exact ⟨h,by simp⟩

theorem both {xs ys : List Row} {u v : Act} (f : Justifies P xs u) (g : Justifies P ys v) :
    Justifies P (xs ++ ys) (fun next => u (v next)) := by
  intro next h
  obtain ⟨ht,first⟩ := f _ h
  obtain ⟨done,last⟩ := g _ ht
  exact ⟨done,fun s hs => (List.mem_append.mp hs).elim (first _) (last _)⟩

theorem ignored (hr : P r) (c : Covers r s) :
    Justifies P [s] (fun next => next) := by
  intro next h
  refine ⟨h,?_⟩
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact ⟨r,hr,c⟩

end Keng.Packed
