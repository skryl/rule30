import Rule30.BobbinRelayRailTwinStageRaceGuardStock

/-!
The instruction list can be infinite and eventually periodic. The
initial tape uses just two literal instruction words, each at a fixed
phase. No partial sum or intermediate zero result is loaded.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


namespace Stable

def input (f : Program) := Rec.concat (Nat.testBit 0) 3 (Renew.adapter .flip (stream f 0))
def prepared (b : Bool) :=
  Rec.concat (Repeat.unscan (pulse.take 4) (bits b).testBit) 195
    (Repeat.unscan (pulse.take 4) minus)

def tick (j : Nat) := 4+1275*j
def ray (j : Nat) := 22+1816*j
def count (f : Program) : Nat → Nat
  | 0 => 0
  | j+1 => updated (count f j) (f (2*j)) (f (2*j+1))
def mark (f : Program) : Nat → Bool
  | 0 => true
  | j+1 => f (2*j+1)
def safe (f : Program) (j : Nat) :=
  ∀r,r<j → valid (count f r) (f (2*r)) (f (2*r+1))

variable {f : Program} {j : Nat}

theorem segmentAt (f : Program) (j : Nat) :
    drop (input f) (22+908*j)=Repeat.unscan (pulse.take 4) (stream f j) := by
  induction j with
  | zero =>
    rw [show 22+908*0=3+19 by decide,Rec.split,input,Rec.tail,Renew.adapter,Rec.tail]
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Rec.split,ih,expose f j,segment,minus,
      unpack (part (guard _) 4),unpack (part base 4)]
    rw [show 908=195+713 by decide,Rec.split,Rec.tail,Rec.tail]

theorem literal (f : Program) (j : Nat) :
    Window (input f) (22+908*j) 908 (prepared (f j)) := by
  intro i hi
  change drop (input f) (22+908*j) i=_
  rw [segmentAt,expose f j,segment,minus,unpack (part (guard _) 4),unpack (part base 4)]
  simp only [prepared,minus,Rec.concat,if_pos (show i-195<713 by omega)]

theorem repeating (f : Program) (m l : Nat) (e : ∀j,m≤j → f (j+l)=f j) :
    Repeats (input f) (22+908*m) (908*l) := by
  intro i hi
  let j := (i-22)/908
  let r := (i-22)%908
  have lt : r<908 := Nat.mod_lt _ (by decide)
  have a : 22+908*j+r=i := by unfold j r;omega
  have b : 22+908*(j+l)+r=i+908*l := by omega
  exact ((congrArg (input f) b.symm).trans ((literal f _ r lt).trans
    (by rw [e _ (by unfold j;omega),←literal f j r lt,a])))

theorem run (h : safe f j) :
    Primed (steps (input f) (tick j)) (ray j) pulse (15*count f j) (Turn.lead (mark f j)) ∧
    drop (steps (input f) (tick j)) (ray j)=stream f (2*j) := by
  induction j with
  | zero =>
    have base : drop (input f) (2+1)=Renew.adapter .flip (stream f 0) := Rec.tail _ _ _
    exact Renew.release (by decide) base
  | succ j ih =>
    obtain ⟨u,d⟩ := ih (fun r l => h r (by omega))
    have z := write (by unfold ray;omega) u (d.trans (grouped f j)) (h j (by omega))
    rw [show tick (j+1)=tick j+1275 by unfold tick;omega,
      show ray (j+1)=ray j+1816 by unfold ray;omega,steps_add,count,mark]
    exact z

theorem read (h : safe f j) :
    let x := steps (input f) (tick j)
    let i := count f j
    let b := f (2*j)
    let c := f (2*j+1)
    steps x 1 (ray j)=(i==0) ∧ steps x 3 (ray j+3)=result (i==0) b ∧
    steps x 631 (ray j+908)=(i+b.toNat==0) ∧
    steps x 633 (ray j+911)=result (i+b.toNat==0) c := by
  obtain ⟨u,d⟩ := run h
  exact signals (by unfold ray;omega) u (d.trans (grouped f j))

end Stable
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
