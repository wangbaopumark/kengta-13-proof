import ReadRows
import AllInputs
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace Keng.Packed
noncomputable def codes : Tree := readRows "Data/rows.dat" width 2048
noncomputable def data := readAt codes 2048

theorem root : dominates (pool data 1) startRow = true := by decide +kernel
#print axioms root
end Keng.Packed
