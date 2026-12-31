import OrderComplete
import Realize
import ExitRule
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
namespace Keng.Order

abbrev MainPool := Packed.inPool (Packed.pool Packed.data) 332133

theorem classify (env : Envelope MainPool) {ks : List Nat} {u : Player}
    (run : play initial ks = some u) (win : u.pos = 6) :
    Passes initial ks u ∧ ∃ w ∈ orders, outcome ks = some (13,w) := by
  have o := every_winner env run win (exit_threshold run win)
  rw [←observe_play] at run
  cases e : observe initial ks with
  | none => rw [e] at run; contradiction
  | some pair =>
    obtain ⟨v,w⟩ := pair
    rw [e] at run
    have eq : v=u := Option.some.inj run
    subst v
    obtain ⟨_,ok,need⟩ := follow env (certified order_data) card_zero track_start e win o
    refine ⟨need (by decide +kernel),w,ok,?_⟩
    simp [outcome,e,win,o.health]

theorem iff_listed (env : Envelope MainPool) (w : Word) :
    (∃ ks, outcome ks = some (13,w)) ↔ w ∈ orders := by
  refine ⟨?_,realized⟩
  rintro ⟨ks,h⟩
  have won := h
  unfold outcome at h
  cases e : observe initial ks with
  | none => simp [e] at h
  | some pair =>
    obtain ⟨u,v⟩ := pair
    have win : u.pos = 6 := by
      by_cases ne : u.pos=6
      · exact ne
      simp [e,ne] at h
    obtain ⟨_,z,mem,a⟩ := classify env (logged e) win
    rw [won] at a
    cases a
    exact mem

#print axioms order_data
#print axioms classify
#print axioms iff_listed
end Keng.Order
