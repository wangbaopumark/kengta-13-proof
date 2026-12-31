import Shape
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Keng

variable {x y : Nat}
-- Equal counts within nested sets force the same individual pickups.
theorem sameTiles {t p : Nat} (sub : x ⊑ y) (h : qty x t = qty y t)
    (i : p < 169) (e : tile p = t) : Has x p ↔ Has y p := by
  refine ⟨sub p,fun hy => ?_⟩
  let l := (cells t).filter y.testBit
  have em : p ∈ l := List.mem_filter.mpr ⟨by simp [cells,i,e],hy⟩
  refine (List.length_filter_eq_length_iff (l:=l) (p:=x.testBit)).mp ?_ p em
  unfold l
  rw [List.filter_filter]
  have k : (fun j => x.testBit j && y.testBit j) = x.testBit := by
    funext j
    cases q : x.testBit j
    · rfl
    · exact sub j q
  rw [k]
  exact h

def valuable (t : Nat) : Prop := t ∈ [27,28,29,31,32,33,34,47,49]
def leftBehind (p : Nat) : Prop := p = 103 ∨ p = 153 ∨ p = 167
instance (t : Nat) : Decidable (valuable t) := by unfold valuable; infer_instance
instance (p : Nat) : Decidable (leftBehind p) := by unfold leftBehind; infer_instance

theorem tight_loot : ((List.range 169).all fun p =>
    decide (valuable (tile p) → (Has tightMask p ↔ ¬leftBehind p))) = true := by
  decide +kernel

theorem Optimum.perType {s : Player} (o : Optimum s) {t : Nat} (h : valuable t) :
    qty s.used t = qty tightMask t := by
  obtain ⟨a,d,q,y,m,z,_⟩ := maskStats
  have w := o.attack
  have v := o.defense
  have r := o.total
  have u := o.shield
  have f := o.empty
  have a1 := qtyMono o.subset 31
  have a2 := qtyMono o.subset 32
  have a3 := qtyMono o.subset 33
  have a4 := qtyMono o.subset 34
  unfold income at y r
  unfold atk at a w
  unfold defn at d v
  unfold gems at q u
  unfold axes at m f
  unfold bombs at z f
  simp only [valuable,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h <;> subst t <;> omega

theorem Optimum.loot {s : Player} (o : Optimum s) (p : Nat)
    (b : p < 169) (v : valuable (tile p)) :
    Has s.used p ↔ ¬leftBehind p := by
  have e := of_decide_eq_true (List.all_eq_true.mp tight_loot p (List.mem_range.mpr b))
  exact (sameTiles o.subset (o.perType v) b rfl).trans (e v)

-- The three exceptions are exactly an attack, a defense, and a 25 HP potion.
theorem missing_types : tile 103 = 27 ∧ tile 153 = 28 ∧ tile 167 = 31 := by decide +kernel
#print axioms Optimum.loot

end Keng
