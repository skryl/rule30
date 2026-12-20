import Rule30.BobbinLogicReturnOdometerProbe
import Rule30.BobbinLogicEnergyResult

/-! A table addressed by placing one and the same probe between
copies of one and the same seven-residue word. Every address uses
an equal-width installation. An ordinary high issues the requested
binary appendant in the original cyclic tag system. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Odometer
open Action (act below rep)
open HiddenTile.Ivy.Fifo (Word line table tick)
open Branch (jump)
set_option Elab.async false

def header (k : Nat) := Drift.command 0 (encode k 0) [0]
def tape (k : Nat) (u : Tape) (i : Nat) := Energy.literal 0 (header k++bank k u i)
def date (k : Nat) (u : Tape) (i : Nat) := stamp (tape k u i) (29*k+2)

theorem loaded {k i : Nat} {u : Tape} {f : Nat → Digit}
    (a : Reader k f u) (b : i<5^k) :
    read (tape k u i) (stamp (tape k u i) (29*k))=
      ⟨0,[0]++below u (encode k i)++unit⟩ := by
  have e := inspect a b
  have q := (Drift.written 0 (encode k 0) [0]).run e.1
  rw [length,exit,e.2,←List.append_assoc] at q
  rw [Fifo.exact,tape,Energy.install]
  exact q

def adjust (f : Nat → Digit) (i : Nat) : Digit := f i-2

theorem issue {k i : Nat} {u : Tape} {f : Nat → Digit}
    (a : Reader k (adjust f) u) (b : i<5^k) :
    let w := tape k u i
    let t := date k u i
    phase t=f i ∧ ∃v,line source w t=true::v ∧ line source w (t+1)=v++birth (f i) := by
  let w := tape k u i
  let t := date k u i
  have g := loaded a b
  have r : read (tape k u i) (stamp (tape k u i) (29*k+1))=
      send 0 ([0]++below u (encode k i)++unit) := by
    rw [stamp,generation,g];rfl
  have e : phase t=f i := by
    dsimp only [t]
    rw [date,stamp,←scan.write,←read,r]
    rw [Affine.endAt,(show ∀d : Digit,0+d=d by decide)]
    change jump ([0]++below u (encode k i)++unit)=_
    rw [Branch.joinJump,Branch.joinJump,(a i b).2,adjust]
    exact (show ∀d : Digit,jump [0]+(d-2)+jump unit=d by decide) _
  have m : line source w t=true::[false,false,false,false]++
      children (send 0 (below u (encode k i)++unit)).ones := by
    dsimp only [w,t]
    rw [date,stamp,produced,r,List.append_assoc,send.append];rfl
  refine ⟨e,_,m,?_⟩
  change line source w (t+1)=_++birth (f i)
  have g : table source t=birth (f i) := congrArg birth e
  rw [tick,m,g];rfl

theorem width (k : Nat) (u : Tape) {i : Nat} (b : i<5^k) :
    (tape k u i).length=5*((header k).length+u.length+7*5^k) := by
  have size (w : Tape) : (w.flatMap Gate.slot).length=5*w.length := by
    induction w with
    | nil => rfl
    | cons d w ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
          (show ∀d,(Gate.slot d).length=5 by decide)];omega
  have l (n : Nat) : (rep unit n).length=7*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [rep,List.length_append,ih,show unit.length=7 by rfl];omega
  rw [tape,Energy.literal,List.length_append,List.length_replicate,size,bank,
      List.length_append,List.length_append,List.length_append,l,l,
      show (0 : Digit).val=0 by rfl]
  omega

theorem lookup (k : Nat) (f : Nat → Digit) :
    ∃u,∀i,i<5^k →
      let w := tape k u i
      let t := date k u i
      w.length=5*((header k).length+u.length+7*5^k) ∧ phase t=f i ∧
      ∃v,line source w t=true::v ∧ line source w (t+1)=v++birth (f i) := by
  obtain ⟨u,a⟩ := reader k (adjust f)
  exact ⟨u,fun _ b => ⟨width k u b,issue a b⟩⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Odometer
