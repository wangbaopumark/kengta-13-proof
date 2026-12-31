import Maximum
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace Keng.Fast

-- Convenience cross-check only. Final.lean does not import this module.
def rowText : String := include_str "Data/rows.dat"
def linkText : String := include_str "Data/links.dat"
def atlas := loadBook rowText.toUTF8 linkText.toUTF8

theorem checked : header atlas 332133 = true ∧ batch atlas 0 332133 = true := by
  native_decide

theorem quick_maximum :
    score routeA = some 13 ∧ score routeB = some 13 ∧
    ∀ ks hp, score ks = some hp → hp ≤ 13 :=
  dataImplies atlas 332133 checked.1 checked.2

#check quick_maximum
#print axioms dataImplies
#print axioms quick_maximum

end Keng.Fast
