import Rule30.BobbinRelayPageTrace
import Rule30.BobbinLogicReturnGate

/-!
The generated choice on the original five-rule FIFO agrees with
the physical head. The selected tape starts with literal phase-zero
command alignment. Every NAND high of that tape is matched by a
raw, strictly ordered site sample on the one Rule 30 run.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Pages
open HiddenTile.Holly.Home
open HiddenTile.Ivy.Fifo (Word line)
open Quad.Command.BobbinStation.Bank
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

def args (s : Program) (r : Bool) := select r s.a::select r s.b::column s r
def circuit (s : Program) (r : Bool) := Array.Source.circuit (column s r).length
def payload (s : Program) (r : Bool) :=
  Fifo.Action.labels (Fifo.Exact.program Fifo.Exact.verdict (args s r) (circuit s r))
def tape (s : Program) (p q : Bool) :=
  Fifo.Return.loadGate (payload s false) (payload s true) p q
def offset (s : Program) (p q : Bool) := Fifo.stamp (tape s p q) 24
def target (s : Program) (r : Bool) := Array.Source.tape (column s r) (select r s.a) (select r s.b)
def localDate (s : Program) (r : Bool) (k : Nat) :=
  Fifo.Exact.date Fifo.Exact.verdict (args s r) (circuit s r) ((args s r).length+k)
def high (s : Program) (p q : Bool) (k : Nat) := offset s p q + localDate s (p && q) k
def halted (s : Program) (p q : Bool) := ∃ t,line source (tape s p q) t=[]
def measured (s : Program) (p q : Bool) (a : Finite.Point) :=
  run (board s p q) (Finite.clock a.1) a.2

variable {s : Program} {p q r : Bool} {k j : Nat}

theorem choice (s : Program) (p q : Bool) :
    let u := tape s p q
    Fifo.read u (Fifo.stamp u 15)=
      Fifo.Return.markedPage (Fifo.Exact.image (payload s false))
        (Fifo.Exact.image (payload s true)) (run (board s p q) 13 2562) := by
  rw [pin]
  exact Fifo.Return.andSignal _ _ p q

theorem enters (s : Program) (p q : Bool) (t : Nat) :
    let u := offset s p q+t
    let r := run (board s p q) 13 2562
    Fifo.phase u=Fifo.phase t ∧ line source (tape s p q) u=line source (target s r) t := by
  rw [pin]
  have z := Fifo.Return.load_run (payload s false) (payload s true) p q t
  have a : (if p && q then Fifo.load (payload s true) else Fifo.load (payload s false))=
      target s (p && q) := by cases (p && q) <;> rfl
  dsimp only at z
  rw [a] at z
  exact z

theorem halts (s : Program) (p q : Bool) : halted s p q ↔ answer s (p && q)=true := by
  have a : (if p && q then Fifo.load (payload s true) else Fifo.load (payload s false))=
      target s (p && q) := by cases (p && q) <;> rfl
  rw [halted,tape,Fifo.Return.load_halt,a,target,Array.Source.exhausts]
  rfl

theorem result (s : Program) (p q : Bool) :
    (halted s p q ↔ detector.eventually (board s p q)) ∧
    (halted s p q ↔ ∃ t,found (board s p q) t) := by
  rw [halts,←fires]
  exact ⟨exists_congr fun t => (allTicks s p q t).2.symm,
    exists_congr fun t => (allTicks s p q t).1.symm⟩

theorem fixed :
    encoding.left=Serial.west ∧ encoding.right=Serial.east ∧
    ∀ s p q,(encoding.data (raw s p q)).length≤2906851+2837110*s.data.length ∧
      (halted s p q ↔ detector.eventually (encoding.row (raw s p q))) ∧
      (halted s p q ↔ ∃ t,found (encoding.row (raw s p q)) t) := by
  refine ⟨rfl,rfl,fun s p q => ⟨bound s p q,?_⟩⟩
  rw [prepared]
  exact result s p q

theorem sourceAt (l : k<(schedule s.data.length).length) (p q : Bool) :
    let r := p && q
    (Fifo.Action.result (args s r) (circuit s r))[(args s r).length+k]?=
      some (measured s p q (schedule s.data.length)[k]) := by
  have a := physical s p q
  rw [pin] at a
  dsimp only at a ⊢
  rw [Fifo.Action.result,args,circuit,←a,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_eq_getElem l];rfl

theorem generated (l : k<(schedule s.data.length).length) (p q : Bool) :
    let t := high s p q k
    let b := measured s p q (schedule s.data.length)[k]
    Fifo.phase t=Fifo.Exact.phaseOf b ∧
      ∃ ys,line source (tape s p q) t=true::ys ∧
        line source (tape s p q) (t+1)=ys++Fifo.Exact.mark b := by
  let t := localDate s (p && q) k
  obtain ⟨u,e⟩ := List.getElem?_eq_some_iff.mp (sourceAt l p q)
  have a := enters s p q t
  have c := enters s p q (t+1)
  rw [pin] at a c
  dsimp only at a c ⊢
  rw [high,←e,a.1,a.2,Nat.add_assoc,c.2]
  exact Fifo.Exact.generated _ _ _ _ u

theorem ordered (l : j<(schedule s.data.length).length) (u : k<(schedule s.data.length).length)
    (e : j<k) (p q : Bool) :
    high s p q j<high s p q k ∧
      Finite.clock (schedule s.data.length)[j].1<Finite.clock (schedule s.data.length)[k].1 := by
  have h := (List.getElem?_eq_some_iff.mp (sourceAt u p q)).choose
  have a := List.pairwise_iff_getElem.mp (sorted s.data.length) _ _ l u e
  unfold Finite.before at a
  refine ⟨Nat.add_lt_add_left (Fifo.Exact.increasing _ _ _ _ _ (by omega) h) _,?_⟩
  unfold Finite.clock period
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Pages
