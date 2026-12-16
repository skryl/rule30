import Rule30.CopperCodaWire

/-! The fixed eight-phase Latch program. Every supplied prefix runs beside all moving commands. No local match can be false. Longer prefixes cover arbitrarily many genuine cycles in a positive run. -/
namespace Rule30.Copper.Coda
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)


set_option Elab.async false
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock raw shape)
open Flare.Focus.Path (state live)
open Binary (age parse Move elapsed)
open Dial.Seal (width radius order)

open Track.Latch (Emitter)

def Concurrent (q : Layout) :=
  ∀k,let y := frame q.row (q.tapDate k)
     let s := state q.p q.w k
     (∀j w,GuardBeacon.parse q.clock (Fast.raw q.p).length y j w=true ↔ k=j ∧ w=s.tape) ∧
     q.pin k=s.tape.headD true ∧
     (∃d,0<d ∧ (∀v,GuardBeacon.Move q.clock (shape q.p) y v ↔ v=d) ∧
       q.tapDate k+q.pace*d=q.tapDate (k+1))

variable {P v : Word} {H : Prop}

theorem parallel (h : Emitter P v H) (n : Nat) : Concurrent (bench P v n) :=
  fun k => (bench P v n).reads k (active h _ _)

theorem returns (h : Emitter P v H) (n : Nat) {j : Nat} (a : Carillon.Locked P v j)
    (t : Nat) (l : Carillon.date j≤t) :
    Carillon.listen (bench P v n).row t ↔
    ∃i,j+40*i+20<n ∧ t=Carillon.date j+530800*i := by
  rw [show Carillon.listen (bench P v n).row t ↔
      ∃k,Carillon.hit (digits P v) k ∧ k+20<n ∧ t=Carillon.date k from heard _ _ _ _ t]
  rw [← Carillon.last _ _ (fun _ => false),Carillon.samples _ _ h (safe h) a _ l]

theorem compilation {m : Nat} (p : Fin m → Two.Instr (Fin m)) (x : Two.Config (Fin m)) (r : Nat) :
    let q := bench Track.Latch.Fixed.P (Track.Latch.Fixed.word p x)
    let g := Halts (Two.step p) (Two.stopped p) x
    (∀n,Concurrent (q n)) ∧
    (∀n t,Carillon.listen (q n).row t → g) ∧
    ((∃n j,∀i,i≤r → Carillon.Witness (q n).row (j+40*i)) ↔ g) :=
  let h := Track.Latch.Fixed.correct p x
  ⟨parallel h,sound h,recovered h r⟩

end Rule30.Copper.Coda
