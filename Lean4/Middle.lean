import Split
import KernelData
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace Keng

-- The concrete interval is witnessed by a single explicit row of the same
-- checked family. A bad index fails to prove the equality.
deriving instance DecidableEq for Row
theorem middle_chosen :
    Packed.inPool (Packed.pool Packed.data) 332133 Checkpoint.middle :=
  ⟨73290,by decide,by decide +kernel⟩
#print axioms middle_chosen
end Keng
