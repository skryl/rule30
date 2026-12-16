import Rule30.TagRelayApexBridgeEchoFinite
import Rule30.TagRelayApexStampTable

/-! The isolated difference coincides with the corresponding difference in two clock-free detectors. Both reference trajectories use one common installed program. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

namespace Bridge
open Sixteen.Switch (Table)
open Beacon.Long (program)
variable {x v : Row} {i a : Nibble} {f : Nat → Table}

private theorem unique (P Q : Nat → Prop) (t k : Nat) (h : k≤2115) :
    (∃n,t+(2115-k)=541678*n+2115 ∧ (P n ↔ ¬Q n)) ↔
      ((∃n,t=541678*n+k ∧ P n) ↔ ¬(∃n,t=541678*n+k ∧ Q n)) := by
  by_cases e : ∃n,t=541678*n+k
  · obtain ⟨n,e⟩ := e
    have b (m : Nat) : t=541678*m+k ↔ m=n := by omega
    have c (m : Nat) : t+(2115-k)=541678*m+2115 ↔ m=n := by omega
    simp only [b,c,exists_eq_left]
  have b (m : Nat) : t≠541678*m+k := fun g => e ⟨m,g⟩
  have c (m : Nat) : t+(2115-k)≠541678*m+2115 := by have := b m;omega
  simp [b,c]

theorem rolling (g : Ready x (Stream.tape (program f) 0) i)
    (h : Ready v (Stream.tape (program f) 0) a) (dense : Bool) (t : Nat) :
    run x (t+6) sensor≠run v (t+6) sensor ↔
      (Beacon.Long.test Beacon.Long.count dense x t ↔
        ¬Beacon.Long.test Beacon.Long.count dense v t) := by
  rw [trace g h,Beacon.Long.tables g,Beacon.Long.tables h]
  exact unique (fun n => Beacon.Long.state f i n=5)
    (fun n => Beacon.Long.state f a n=5) t 2109 (by decide)

theorem horizontal (g : Ready x (Stream.tape (program f) 0) i)
    (h : Ready v (Stream.tape (program f) 0) a) (t : Nat) :
    run x (t+2115) sensor≠run v (t+2115) sensor ↔
      (Stamp.detector.fires (run x t) ↔ ¬Stamp.detector.fires (run v t)) := by
  rw [trace g h,Stamp.tables g,Stamp.tables h]
  exact unique (fun n => Beacon.Long.state f i n=5)
    (fun n => Beacon.Long.state f a n=5) t 0 (by decide)

end Bridge


end Rule30.TagRelay.Apex
