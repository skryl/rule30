import Rule30.BobbinLogicTailBoundaryPulseClock
import Rule30.BobbinLogicTailBoundaryPulseMeet
import Rule30.GridRevisitVisitQuadPulseBeatMeetRelay
import Rule30.BobbinRelayRailTwentyThreeParallelFieldFixedPower

/-! The two-count coincidence writes a command. Every later NAND
reads that command or the output of the preceding NAND. A finite
prefix of the stock suffices up to a specified depth. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace Field.Pair.BoundaryPulse.Meet
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane (Arrived)

variable {x s : Tape} {n : Nat} {z : Bool}

def feed (f : Nat → Bool) := load (Nand.cap (Nand.Stream.code f 0))

def stock (f : Nat → Bool) := Nand.cap (Nand.Stream.code f 0)

theorem registerPrefix (f : Nat → Bool) (k : Nat) (hn : 2≤n) (h : Mark x n (register z))
    (d : ∀i<61+1599*k,drop x n i=stock f i) :
    steps x (42+1063*k) (n+60+1599*k)=Nand.Stream.state f z k := by
  let y := Rec.concat x n (stock f)
  have pre : ∀i<n,x i=y i := fun _ l => (if_pos l).symm
  have h' : Mark y n (register z) := ⟨Race.Guard.agree hn h.future pre⟩
  have v : ∀i<n+61+1599*k,x i=y i := by
    intro i l
    by_cases u : i<n
    · exact pre _ u
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤i)
    change drop x n j=drop y n j
    rw [show drop y n=stock f from Rec.tail _ _ _]
    exact d _ (by omega)
  rw [Machine.Fixed.tickSame v _ _ (by omega : n+60+1599*k<n+61+1599*k)]
  have r := Nand.write (s:=Nand.Stream.code f 0) hn h' (Rec.tail _ _ _)
  have a := (Nand.Stream.restart (by omega) r k).bit
  rw [←steps_add] at a
  simpa only [Nat.zero_add] using a

theorem enter (f : Nat → Bool) (h : Future x (n+157) (finish z))
    (d : drop x (n+157)=feed f) :
    Nand.Ready (steps x 78) (n+283) (!z) (Nand.Stream.code f 0) := by
  rw [feed] at d
  obtain ⟨u,v⟩ := run (by omega) h d
  have g := Nand.write (by omega) u v
  rw [←steps_add] at g
  exact g

theorem runAll (f : Nat → Bool) (k : Nat) (h : Future x (n+157) (finish z))
    (d : drop x (n+157)=feed f) :
    Nand.Ready (steps x (78+1063*k)) (n+283+1599*k) (Nand.Stream.state f (!z) k)
      (Nand.Stream.code f k) := by
  have a := Nand.Stream.restart (by omega) (enter f h d) k
  rw [←steps_add,Nat.zero_add] at a
  simpa only [Nat.zero_add] using a

theorem runPrefix (f : Nat → Bool) (k : Nat) (h : Arrived x n s z)
    (d : ∀i<127+1599*k,s i=feed f i) :
    steps x (78+1063*k) (n+283+1599*k)=Nand.Stream.state f (!z) k := by
  let y := Rec.concat x (n+157) (feed f)
  have pre : ∀i<n+157,x i=y i := fun _ l => (if_pos l).symm
  have h' : Future y (n+157) (finish z) := Race.Guard.agree (by omega) h.more pre
  have v : ∀i<n+284+1599*k,x i=y i := by
    intro i l
    by_cases u : i<n+157
    · exact pre _ u
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n+157≤i)
    change drop x (n+157) j=drop y (n+157) j
    rw [h.tail,show drop y (n+157)=feed f from Rec.tail _ _ _]
    exact d _ (by omega)
  rw [Machine.Fixed.tickSame v _ _ (by omega : n+283+1599*k<n+284+1599*k)]
  exact (runAll f k h' (Rec.tail _ _ _)).bit

end Field.Pair.BoundaryPulse.Meet

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
