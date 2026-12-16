import Rule30.ForwardLoomB67ParityPrint

namespace Rule30.ForwardLoom.B67.Parity
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open Bobbin.Dispatch (parity)
set_option Elab.async false

open Quad.Glider.Courier
open Rotor.Front.Pair.Compass.Queue
open Cable
open Bobbin.Dispatch (Timed setup tempo start onTime read tap writing evaluate xorWith reports splice)

theorem alarm (P w v : Word) :
    reports (board P w v) ↔ parity w=true := by
  obtain ⟨a,b⟩ := (timed P false (ops w v)).correct
  rw [board,reports,a.alarm,b,compute,Bool.false_xor]

theorem quiet (P w v : Word) (e : parity w=false) :
    ∀t,run (board P w v) t 2=Flare.Column.Heartbeat.pulse t := by
  obtain ⟨a,b⟩ := (timed P false (ops w v)).correct
  rw [compute,Bool.false_xor,e] at b
  exact (a.stable b).2.1

theorem first_alarm (P w v : Word) (e : parity w=true) :
    let x := board P w v
    let t := Oscillator.delay (tempo (w.length+v.length))
    (∀i<t,run x i 2=Flare.Column.Heartbeat.pulse i) ∧ Flare.Column.Heartbeat.pulse t=true ∧
    run x t 2=false ∧ Flare.Column.Heartbeat.breaks x t ∧ Flare.first x (t+1) := by
  obtain ⟨a,b⟩ := (timed P false (ops w v)).correct
  rw [compute,Bool.false_xor,e] at b
  rw [←size]
  exact a.missing b

theorem emits (P pre : Word) (d : Bool) (post v : Word) :
    let w := pre++d::post
    let n := w.length+v.length
    let k := pre.length
    let x := board P w v
    run x (33*k+32) (writing n k)=(d ^^ parity pre) ∧
      Bobbin.Dispatch.read x n (k+1)=run x (33*k+32) (writing n k) := by
  dsimp only
  have a := gates P false (pre.map xorWith) (xorWith d) (ops post v)
  have z : pre.map xorWith ++ xorWith d :: ops post v=ops (pre++d::post) v := by
    simp [ops]
  dsimp only at a
  rw [z,size,List.length_map] at a
  have b := flags P pre (d::post) v
  unfold board at *
  rw [b] at a
  exact ⟨a.2.2.2.1,by rw [a.2.2.2.2,a.2.1,a.2.2.1];simp [xorWith]⟩

def edit (P pre : Word) (d : Bool) (post v : Word) :=
  let w := pre++d::post
  let n := w.length+v.length
  let k := pre.length
  let x := board P w v
  splice x (33*k) (endpoint (start n) k) (!(run x (33*k+32) (writing n k)))

theorem reversal (P pre : Word) (d : Bool) (post v : Word) :
    (∃t,Flare.lit (edit P pre d post v t)) ↔ ¬reports (board P (pre++d::post) v) := by
  have a := atPrefix P false (pre.map xorWith) (xorWith d::ops post v)
  have z : pre.map xorWith ++ xorWith d :: ops post v=ops (pre++d::post) v := by
    simp [ops]
  rw [z,size,List.length_map] at a
  let w := pre++d::post
  let n := w.length+v.length
  have e := a.edit (!(run (board P w v) (33*pre.length+32) (writing n pre.length)))
  refine Iff.trans e ?_
  unfold n w
  rw [alarm,compute,(emits P pre d post v).1]
  have app (x y : Word) : parity (x++y)=(parity x ^^ parity y) := by
    induction x with
    | nil => simp [parity]
    | cons b x ih => rw [List.cons_append,parity,parity,ih,Bool.xor_assoc]
  rw [app,parity]
  unfold xorWith
  cases d <;> cases parity pre <;> cases parity post <;> decide

end Rule30.ForwardLoom.B67.Parity
