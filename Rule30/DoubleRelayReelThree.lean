import Rule30.DoubleRelayReelStock

/-!
A three-cell Rule 110 strip. Every six ticks a moving eleven-cell code
regenerates, with the three logical bits at consecutive sites 8,9,10.
The infinite west has period 38 from the start. Outside the code the
entire east is free.
-/
namespace Rule30.DoubleRelay.Reel.Three
open Packet Routing Routing.Op
set_option Elab.async false

abbrev State := Bool × Bool × Bool
def number (s : State) := 4*s.1.toNat+2*s.2.1.toNat+s.2.2.toNat
def code (s : State) : Nat := [80,1033,622,1776,282,1520,942,2032][number s]!
def update (s : State) : State :=
  let (a,b,c) := s
  (rule false a b,rule a b c,rule b c false)
def states (s : State) : Nat → State
  | 0 => s
  | k+1 => update (states s k)
def read (x : Row) : State := (x 8,x 9,x 10)
def packet (x : Row) (s : State) := Has x 0 11 (code s)
def command : Op := ⟨6,10,19,5⟩
def west : Row := fun i => (5177017424:Nat).testBit (i%38).toNat
def seed (s : State) (r : Row) : Row := fun i =>
  if i<0 then west i else if i<11 then (code s).testBit i.toNat else r i
def frame (x : Row) (k : Nat) := visit 6 4 x k

structure Live (x : Row) (s : State) : Prop where
  left : LeftEq x west
  here : packet x s

variable {x : Row} {s : State}

theorem formula (a b c : Bool) :
    update (a,b,c)=(a || b,rule a b c,c) := by decide +revert +kernel

theorem decode (s : State) :
    ((code s).testBit 8,(code s).testBit 9,(code s).testBit 10)=s := by
  obtain ⟨a,b,c⟩ := s
  decide +revert +kernel

theorem packet.read (h : packet x s) : Three.read x=s := by
  have a : x 8=(code s).testBit 8 := (h 8 (by decide)).symm
  have b : x 9=(code s).testBit 9 := (h 9 (by decide)).symm
  have c : x 10=(code s).testBit 10 := (h 10 (by decide)).symm
  rw [Three.read,a,b,c,decode]

theorem safe : command.Safe := by constructor <;> decide +kernel

theorem periodic (i : Int) : west (i-38)=west i := by
  rw [west,west,show (i-38)%38=i%38 by omega]

theorem present : command.Present west := by
  have e (j : Fin 10) : (19:Nat).testBit j.val=west (-10+j.val) :=
    by decide +revert +kernel
  exact fun i hi => e ⟨i,hi⟩

private theorem periodCheck (i : Fin 38) : run west 6 (i.val-4)=west i.val := by
  decide +revert +kernel

theorem returns (i : Int) : command.turn west i=west i := by
  let j : Fin 38 := ⟨(i%38).toNat,by omega⟩
  have e (k : Int) : west (i+k)=west (j.val+k) := by
    unfold west
    rw [Int.add_emod i k,Int.add_emod (j.val:Int) k,show (↑j.val:Int)%38=i%38 by dsimp [j];omega]
  have u : run west 6 (i-4)=run west 6 (j.val-4) := by
    have shift (t : Nat) (k : Int) : run west t (i+k)=run west t (j.val+k) := by
      induction t generalizing k with
      | zero => exact e k
      | succ t ih =>
        simp only [run,Rule30.step,Int.add_sub_assoc,Int.add_assoc,ih]
    exact shift 6 (-4)
  change run west 6 (i+(6:Int)-10)=west i
  rw [show i+(6:Int)-10=i-4 by omega,u,periodCheck]
  simpa using (e 0).symm

theorem Left (l : LeftEq x west) : LeftEq (command.turn x) west :=
  fun i hi => (shield safe (present.other l) l i hi).trans (returns i)

private theorem transition (s : State) (e : Fin 4) :
    command.gate 11 (code s) (code (update s)) e.val=true := by
  obtain ⟨a,b,c⟩ := s
  decide +revert +kernel

theorem Live.step (h : Live x s) : Live (command.turn x) (update s) :=
  ⟨Left h.left,act safe (present.other h.left) h.here (transition _)⟩

theorem start (s : State) (r : Row) : Live (seed s r) s := by
  refine ⟨fun i l => if_pos l,?_⟩
  intro i hi
  rw [seed,if_neg (by omega),if_pos (by omega)]
  simp

theorem step (x : Row) : frame x 1=command.turn x := by
  funext j
  change run x 6 (j-4*(1:Int))=run x 6 (j+(6:Int)-10)
  congr 1
  omega

theorem Live.again (h : Live x s) (k : Nat) : Live (frame x k) (states s k) := by
  induction k with
  | zero => rwa [frame,visit_zero,states]
  | succ k ih =>
    rw [frame,visit_add,states]
    change Live (frame (frame x k) 1) _
    rw [Three.step]
    exact ih.step

theorem Live.report (h : Live x s) (k : Nat) :
    (run x (6*k) (8-4*(k:Int)),run x (6*k) (9-4*(k:Int)),run x (6*k) (10-4*(k:Int)))=
    states s k := (h.again k).here.read

theorem sweep (s : State) (r : Row) (k : Nat) :
    read (frame (seed s r) k)=states s k := ((start s r).again k).here.read

/-- Read the next actual triple as the Rule 110 image of the previous
actual triple. No reader or update word intervenes between the rows. -/
theorem Live.feedback (h : Live x s) (k : Nat) :
    read (frame x (k+1))=update (read (frame x k)) := by
  rw [(h.again (k+1)).here.read,(h.again k).here.read,states]

end Rule30.DoubleRelay.Reel.Three
