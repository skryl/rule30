import Rule30.CompassBellBridgeReach
import Rule30.CompassBellExample

/-!
Two physically fixed cells can hear the Bell crossing. The cells
stay put during each read. In spite of the thinning, their witness
word can still occur off schedule on the moving observation line.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Bridge
open Ruler (frame)
open StationGap (Reads)

/-- An arbitrary payload behind the buffer cannot spoil the test. -/
theorem preserved {x : Row} {d : Nat}
    (h : ∀ i≥-(↑d:Int), x i=seed i) (s t : Nat) :
    Reads (run (frame x s) t) (↑t-↑(d/2)) d ↔ Clear (s+t) d := by
  rw [show (↑t:Int)-↑(d/2)=0+↑t-↑(d/2) by omega,StationGap.at_time,
    ←Ruler.add,Int.zero_sub,Clear,Ruler.same h _ 0 (by omega)]
  apply and_congr_left
  intro _
  exact forall_congr' fun i => forall_congr' fun lo => by rw [Ruler.same h _ i lo]

/-- Every chosen width eventually rings again, at a translated position. -/
theorem late (s b d : Nat) (lo : 12≤d) :
    ∃ t : Nat, b<t ∧ Reads (run (frame seed s) t) (↑t-↑(d/2)) d := by
  obtain ⟨k,p⟩ := exists_period d lo
  have a := Nat.le_mul_of_pos_left (s+b+1)
    (Nat.mul_pos (by decide : 0<416) (Nat.two_pow_pos k))
  refine ⟨416*2^k*(s+b+1)-s,by omega,?_⟩
  rw [sensors,p]
  exact ⟨s+b+1,by omega⟩

theorem dates :
    time four 0 0 [true]=5344 ∧ time four 0 1 [true]=3008512 ∧
      time four 0 0 []=736 := by
  decide +kernel

/-- The marked bit on the second launch is the one appended by
the first command. The original input has only one bit. -/
theorem generated :
    four.marked (CTS.next (CTS.initial four.prog [true])) ∧
    ¬test (frame seed 5344) 12 ∧
    Reads (run (frame seed 5344) 3003168) 3003158 20 ∧
    gate (frame seed 3008513)=true := by
  refine ⟨⟨rfl,rfl⟩,?_,?_,?_⟩
  · rw [←dates.1,direct _ _ _ _ (by decide) (by decide)]
    exact fun e => (by decide : Bell.phase four 0≠four.mark) e.1
  · have a := stationary four 0 1 [true] 5344 3003168 20 dates.2.1.symm
      (by decide) (by decide)
    exact a.mpr ⟨rfl,rfl⟩
  have e := (gate_value four 0 1 [true]).mpr ⟨rfl,rfl⟩
  rw [dates.2.1] at e
  exact e

/-- The empty initial word never executes the marked command. -/
theorem spurious :
    Reads (run (frame seed (time four 0 0 [])) 96) 90 12 ∧
    ¬Halts CTS.next four.marked (CTS.initial four.prog []) := by
  refine ⟨?_,unmarked four⟩
  rw [dates.2.2]
  exact (sensors 736 96 12).mpr ((phase _).mpr (by decide))

end Rule30.Rotor.Front.Pair.Compass.Bell.Bridge
