import Simulation
import Witness
import Decode
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Keng


def Maximum : Prop :=
  score routeA = some 13 ∧ score routeB = some 13 ∧
  ∀ ks hp, score ks = some hp → hp ≤ 13

theorem dataImplies (b : Book) (n : Nat)
    (start : header b n = true) (pass : batch b 0 n = true) : Maximum :=
  ⟨attainedA, attainedB, upper (certified start fun i hi =>
    batch_ok pass (Nat.zero_le i) (by omega))⟩

#print axioms dataImplies
end Keng
