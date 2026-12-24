import Rule30.BobbinLogicReturnCyclerMerge

/-! A fixed stored word can be released after 15k+9 sweeps. The
two delays alone depend on k. Other letters age on that same queue. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product
open Action (act below rep)
open Drift (Sends Wait flat bead drift)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

def clock (k : Nat) := 15*k+7

theorem beadThree (n : Nat) : bead (n+3)=bead n ∧ drift (n+3)=1+drift n := by
  rw [bead,bead,bead,drift,drift,drift,bead,bead]
  rcases Drift.letters n with h|h|h <;> rw [h,←Nat.add_assoc,←Nat.add_assoc] <;> exact ⟨rfl,rfl⟩

theorem repeatBead (n j : Nat) :
    bead (n+3*j)=bead n ∧ drift (n+3*j)=j+drift n := by
  induction j with
  | zero => rw [Nat.zero_add];exact ⟨rfl,rfl⟩
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,(beadThree _).1,(beadThree _).2,ih.1,ih.2]
    exact ⟨rfl,by omega⟩

theorem neutral (k : Nat) :
    bead (clock k)=bead 7 ∧ phase (drift (clock k))=phase (drift 7) := by
  have h := repeatBead 7 (5*k)
  rw [show clock k=7+3*(5*k) by unfold clock;omega,h.1,h.2]
  exact ⟨rfl,Fin.ext (show (5*k+drift 7)%5=drift 7%5 by omega)⟩

theorem stored (k : Nat) (w : Tape) (q : Digit) :
    Drift.encode (clock k) q w=Drift.encode 7 q w := by
  induction w generalizing q with
  | nil => rfl
  | cons d w ih =>
    rw [Drift.encode,Drift.encode,Drift.token,Drift.token,Drift.lead,Drift.lead,
        (neutral k).1,(neutral k).2,ih]

def left (k : Nat) := Drift.deposit (clock k) (Drift.shifts 2)
def right (k : Nat) := Drift.deposit (clock k) (Drift.shifts 3)
def slot (w : Tape) := Drift.encode 7 4 w

theorem wake (k : Nat) (w : Tape) :
    Wait (15*k+9) (left k ++ slot w ++ right k) w := by
  have l : Wait (clock k) (left k) (Drift.shifts 2) := Drift.deposit_ok _ _
  have r : Wait (clock k) (right k) (Drift.shifts 3) := Drift.deposit_ok _ _
  have m := Drift.encode_ok (clock k) 4 w
  rw [stored] at m
  have a := l.thenRun (show Sends [4,4] (Drift.shifts 2) [1,4] [] from ⟨rfl,rfl⟩)
  have b := r.thenRun (show Sends [1,4] (Drift.shifts 3) [4,4] [] from ⟨rfl,rfl⟩)
  have z := (a.join m).join b
  rw [List.nil_append,List.append_nil] at z
  rw [Wait,show 15*k+9=clock k+2 by unfold clock;omega,Drift.flat.add]
  exact z

theorem ageFlat (j : Nat) : Merge.age j=flat (3*j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Merge.age,Action.rep.back,←Merge.age,ih,Nat.mul_succ,Drift.flat.add]
    rfl

/-- Each unit of the ordinary unary multiplicand has gained 5k+3
ones at the release. The additive bank has stayed still. -/
def aged (k y z : Nat) := ticks 1 (5*z) ++ rep (ticks 1 (5*k+3) ++ [4]) y

theorem bank (k y z : Nat) :
    Wait (15*k+9) (ticks 1 (5*z) ++ Scale.unary y) (aged k y z) := by
  rw [Wait,show 15*k+9=3*(5*k+3) by omega,←ageFlat]
  exact (Reel.copies (Merge.hold _) _).join (Scale.copies (Merge.grow _) _)

def start (w : Tape) (k y z : Nat) : State :=
  Scale.start (left k ++ slot w ++ right k ++ ticks 1 (5*z)) y

theorem release (w : Tape) (k y z : Nat) :
    turns (start w k y z) (15*k+9)=⟨4,w ++ aged k y z⟩ := by
  let u := left k ++ slot w ++ right k ++ (ticks 1 (5*z) ++ Scale.unary y)
  let p := flat (15*k+9)
  have zc := (wake k w).join (bank k y z)
  have e : (4:Digit)::act u p=p++[4] := by
    rw [show act u p=p from zc.1]
    have h := Drift.flat.add (15*k+9) 1
    rw [flat,List.replicate_succ] at h
    exact h
  have g := Scale.closes e
  rw [show below u p=w ++ aged k y z from zc.2,show p.length=15*k+9 from List.length_replicate] at g
  rw [start,Scale.start,List.append_assoc]
  exact g

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product
