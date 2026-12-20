import Rule30.BobbinLogicReturnOdometerSource

/-! Change the register boundary by one sweep. Every operand now
follows the same route through the first 28 sweeps. The final sweep
gives the low digit and leaves the quotient in the original format.
One terminal program word can implement any five-way lookup. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Odometer.Cut
open Action (act below rep)
open Drift (Sends)
open Branch (jump sec)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

def block : Tape := [1,1,3,2,2,3,3,0,4,4,0,0,2,1,1,2,2,4,3,3,4,4,1,0,0]

def route : Tape := [0,1,2,2,0,2,4,4,4,1,1,1,4,4,4,4,3,3,2,4,3,0,1,4,4,2,2,0]
def q (i : Digit) := 2*i
def view (i : Digit) := route++[q i]
def part (i : Digit) := block.take (5*i.val)

theorem derived : send 0 (rep unit 5)=⟨0,block⟩ := by decide +kernel

theorem preparation : Sends route block route unit := by
  apply Reel.sound
  decide +kernel

theorem division : Sends (view 0) (rep block 5) (view 0) block := by
  exact (show Sends route (rep block 5) route (rep unit 5) from
    Scale.copies preparation 5).thenRun (Sends.row derived)

theorem rest (i : Digit) :
    Sends (view 0) (rep block i.val) (view i) (part i) := by
  have g : Sends [0] (rep unit i.val) [q i] (part i) := by
    apply Reel.sound
    decide +revert +kernel
  exact (show Sends route (rep block i.val) route (rep unit i.val) from
    Scale.copies preparation i.val).thenRun g

theorem readout (n : Nat) :
    Sends (view 0) (rep block n) (view (phase n)) (rep block (n/5)++part (phase n)) := by
  have g : Sends (view 0) (rep (rep block 5) (n/5)) (view 0) (rep block (n/5)) :=
    Scale.copies division (n/5)
  have a := g.join (rest (phase n))
  rw [←Action.rep.mul,←Action.rep.add,show 5*(n/5)+(phase n).val=n by
    change 5*(n/5)+n%5=n;omega] at a
  exact a

def skip (j : Digit) : Nat := [0,2,1,1,2][j.val]!

def correction (f : Digit → Digit) (j : Digit) :=
  f (3*j)-phase (skip j)-j-jump (part (3*j))

def probe (f : Digit → Digit) := Drift.convert route route (Branch.bank (correction f))
def signal (f : Digit → Digit) (i : Digit) := sec (Branch.bank (correction f)) (q i)

theorem observe (f : Digit → Digit) (i : Digit) :
    Sends (view i) (probe f) (view i) (signal f i) := by
  have g := Drift.realizes route route (Branch.bank (correction f)) rfl
  apply g.thenRun
  exact ⟨congrArg (fun p => [p]) (Branch.bank.quiet _ _),rfl⟩

theorem response (f : Digit → Digit) (i : Digit) :
    jump (signal f i)=f i-phase (skip (q i))-q i-jump (part i) := by
  have a := congrFun (Branch.bank.shifts (correction f)) (q i)
  change jump (signal f i)=correction f (q i) at a
  rw [a,correction,(show ∀i,3*q i=i by decide)]

def front := Drift.command 0 (view 0) [0,1]
def initial (f : Digit → Digit) (n : Nat) := front++(rep block n++probe f)
def result (f : Digit → Digit) (m : Nat) (i : Digit) : State :=
  ⟨q i,[0,1]++(rep block m++part i++signal f i)⟩

theorem execute (f : Digit → Digit) (n : Nat) :
    turns ⟨0,initial f n⟩ 29=result f (n/5) (phase n) := by
  have d := readout n
  have c := Drift.written 0 (view 0) [0,1]
  have a : Sends (Scale.arrival 0 (view 0)) front (view 0) [0,1] :=
    ⟨c.first,c.last⟩
  have e := a.join (d.join (observe f _))
  have s : 0::act (initial f n) (Scale.arrival 0 (view 0))=
      Scale.arrival 0 (view 0)++[q (phase n)] := by
    rw [initial,e.1];rfl
  have r := Scale.closes s
  rw [initial,e.2] at r
  exact r

theorem still (m : Nat) : jump (rep block m)=0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rep,Branch.joinJump,ih];rfl

theorem address (f : Digit → Digit) (m : Nat) (i : Digit) :
    (turn (result f m i)).write+phase (skip (q i))=f i := by
  change (send (q i) ([0,1]++(rep block m++part i++signal f i))).write+_=_
  rw [Affine.endAt]
  change q i+jump ([0,1]++(rep block m++part i++signal f i))+_=_
  rw [Branch.joinJump,Branch.joinJump,Branch.joinJump,still,response]
  exact (show ∀a b c d : Digit,a+(jump [0,1]+(0+b+(c-d-a-b)))+d=c by decide) _ _ _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Odometer.Cut
