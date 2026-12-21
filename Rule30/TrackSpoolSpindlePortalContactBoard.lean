import Rule30.TrackSpoolSpindlePortalContactSource

/-!
A finite ordinary row controlled by two independent one-cell inputs.
The rank pin can be changed directly after preparing the program.
No other initialization cell requires a corresponding adjustment.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)

def pin (v : List Op) : Int := ↑(Board.cut v)-3
def board (v : List Op) (i : Nat) (a b : Bool) : Row := fun z=>
  if z<ray i-1 then false else raw v a z ^^ (b && decide (z=ray i))
def atTime (v : List Op) (i : Nat) (a b : Bool) (k : Nat) :=
  Ruler.frame (board v i a b) (Restart.delay v+15*k)

variable {x y : Row} {k : Nat} {a : Bool} {v : List Op}

theorem west (i : Nat) : ray i< -2 := by
  have := bounds i;omega

theorem east (v : List Op) : 0<pin v := by
  rw [pin,Board.cut];omega

theorem literal (v : List Op) (a : Bool) : raw v a (pin v)=a := by
  rw [raw,place,pin,show (↑(Board.cut v):Int)-3+1-↑(Board.cut v)= -↑(2:Nat) by omega,
    Cadence.tape]
  simp [supplyTape,Rec.concat]

theorem common (v : List Op) (a b : Bool) (z : Int) (l : z≠pin v) :
    raw v a z=raw v b z := by
  have g := east v
  have u : (-(z+1-↑(Board.cut v))).toNat≠2 := by unfold pin at l;omega
  simp [raw,place,RingScan.row,supplyTape,Rec.concat,u]

theorem exterior (v : List Op) (i : Nat) (a b : Bool) (z : Int)
    (l : z<ray i-1 ∨ pin v<z) : board v i a b z=false := by
  have w := west i
  have e := east v
  rw [board]
  split
  · rfl
  have g : z≠ray i := by omega
  rw [decide_eq_false g,Bool.and_false,Bool.xor_false,raw,place,RingScan.row]
  split
  · rfl
  have t : (-(z+1-↑(Board.cut v))).toNat<2 := by unfold pin at l;omega
  simp [supplyTape,Rec.concat,show (-(z+1-↑(Board.cut v))).toNat<3 by omega,
    show (-(z+1-↑(Board.cut v))).toNat≠2 by omega]

theorem inputs (v : List Op) (i : Nat) (a b a' b' : Bool) :
    board v i a b (pin v)=a ∧
    board v i a b (ray i)=(raw v false (ray i) ^^ b) ∧
    ∀z,z≠pin v → z≠ray i → board v i a b z=board v i a' b' z := by
  have p := east v
  have u := west i
  refine ⟨?_,?_,?_⟩
  · simp [board,show ¬pin v<ray i-1 by omega,show pin v≠ray i by omega,literal]
  · simp [board,show ¬ray i<ray i-1 by omega,common v a false (ray i) (by omega)]
  intro z l e
  simp [board,common v a a' z l,e]

theorem unaltered (v : List Op) (i : Nat) (a : Bool) (t : Nat) :
    ∀z,ray i-1≤z → Ruler.frame (board v i a false) t z=Ruler.frame (raw v a) t z := by
  apply Ruler.same
  intro z l
  simp [board,show ¬z<ray i-1 by omega]

theorem difference (v : List Op) (i : Nat) (a : Bool) (t : Nat) :
    Rightmost (Ruler.frame (board v i a true) t) (Ruler.frame (board v i a false) t)
      (ray i) := by
  apply Ruler.front
  constructor
  · rw [(inputs v i a true a false).2.1,(inputs v i a false a true).2.1]
    cases raw v false (ray i) <;> decide
  intro z l
  simp [board,show z≠ray i by omega]

theorem matching (v : List Op) (i : Nat) (a b : Bool) (t : Nat) (z : Int) (l : ray i<z) :
    Ruler.frame (board v i a b) t z=Ruler.frame (raw v a) t z := by
  cases b
  · exact unaltered v i a t z (by omega)
  exact ((difference v i a t).2 _ l).trans (unaltered v i a t z (by omega))

theorem line (h : Restart.Valid v (0,a)) (i : Nat) (l : k≤Board.count v a) :
    Aligned (atTime v i a false k) (clock.phase k) (ray i-1) := by
  obtain ⟨d,c⟩ := supplies h
  intro z p q
  rw [atTime,unaltered v i a _ _ p,Ruler.add]
  exact follow d (c _) l z p q

end Contact

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
