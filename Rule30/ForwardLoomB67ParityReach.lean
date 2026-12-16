import Rule30.ForwardLoomB67ParityAlarm

namespace Rule30.ForwardLoom.B67.Parity
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open Bobbin.Dispatch (parity)
set_option Elab.async false

open Bobbin.Dispatch (reports)
open Weave.Counter (Program)

theorem prefix_phase {P : Word} {m j : Nat} (p : Pulse P m j) (h : Nat) (pre post v : Word) :
    let w := pre++post
    let q := Bobbin.Dispatch.read (board P w v) (w.length+v.length) pre.length
    let x := CTS.initial (Shape.table P) (Weave.input (gated m h j w v))
    let center := tile (stride h) m (left m h j w.length) v
    let e := right m h w.length
    iterateSource CTS.next x (boundary P m e w center pre)=
      ⟨Weave.slot (!q),
        fiber P (residual m e w center post) ++ Weave.input (leaves P m false pre)⟩ := by
  dsimp only
  rw [flags]
  exact phased P m _ p.len pre post _

theorem handoff {P : Word} {m j h : Nat} {w : Word} (p : Pulse P m j)
    (g : Fits m h w.length) (v : Word) :
    let queue := Weave.input (gated m h j w v)
    let answer := printed (board P w v) w.length v.length
    ∃t,iterateSource CTS.next (CTS.initial (Shape.table P) queue) t=
      CTS.initial (Shape.table P) (Weave.input (answer.flatMap (emit P))) := by
  have e := (machine P).reached (false,gated m h j w v) (2+(h+2))
  rw [bridge p g] at e
  exact ⟨_,e⟩

theorem selected {P : Word} {m j h : Nat} {w : Word} (p : Pulse P m j)
    (g : Fits m h w.length) (v : Word) (i : Nat) (hi : i<v.length) :
    (generated P m h j w v)[stride h*i+stride h/2]?=
      some (bit (board P w v) (w.length+v.length) (w.length+i)) := by
  rw [action p g v i hi,←printed_exact P,printed,List.getElem?_ofFn,dif_pos hi]

theorem alternative {P : Word} {m j h : Nat} {w : Word} (p : Pulse P m j)
    (g : Fits m h w.length) (v : Word) :
    Halts CTS.next CTS.halted (CTS.initial (Shape.table P) (Weave.input (gated m h j w v))) ↔
      reports (board P w v) ∨ Weave.Stops (machine P).compile (false,v.flatMap (emit P)) := by
  rw [alarm]
  exact outcome p g _

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))
variable {h : Nat} {w : Word}

theorem coupled (g : Fits (unit p) h w.length) :
    Halts CTS.next CTS.halted (CTS.initial (Binary.source p) (Weave.input (queue p s h w))) ↔
      reports (board (Binary.payload p) w (raw p s)) ∨ Halts (Two.step p) (Two.stopped p) s := by
  rw [alarm]
  exact counter p s g

theorem exit (g : Fits (unit p) h w.length)
    (a : ¬reports (board (Binary.payload p) w (raw p s))) :
    ∃t,iterateSource CTS.next
      (CTS.initial (Binary.source p) (Weave.input (queue p s h w))) t =
      CTS.initial (Binary.source p) (Binary.input p s) := by
  rw [alarm] at a
  exact resume p s g (Bool.eq_false_iff.mpr a)

theorem full (g : Fits (unit p) h w.length)
    (a : ¬Halts (Two.step p) (Two.stopped p) s) :
    reports (board (Binary.payload p) w (raw p s)) ↔
      Halts CTS.next CTS.halted (CTS.initial (Binary.source p) (Weave.input (queue p s h w))) := by
  rw [coupled p s g,or_iff_left a]

def toy : Word := [true,false,true,true]
def seed : Word := [false,false,true,true,true,true,true]
def orbit : Weave.State :=
  (true,[true,false,true,true,true,false,true,true,true,false,true,true])

theorem pulse : Pulse toy 2 3 := ⟨rfl,by decide,by decide⟩

theorem loop : (machine toy).state (false,seed.flatMap (emit toy)) 3=orbit ∧
    (machine toy).state orbit 5=orbit := by decide +kernel

theorem endless : ¬Weave.Stops (machine toy).compile (false,seed.flatMap (emit toy)) := by
  rw [shifted _ _ 3,loop.1,Weave.Machine.terminal]
  rintro ⟨k,e⟩
  have cycle : (machine toy).state orbit (5*k)=orbit := by
    clear e
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,Weave.Machine.advance,ih,loop.2]
  have z := empty_later (machine toy) _ e (4*k)
  rw [←Weave.Machine.advance,show k+4*k=5*k by omega,cycle] at z
  contradiction

theorem exact_alarm (g : Fits 2 h w.length) :
    reports (board toy w seed) ↔ Halts CTS.next CTS.halted
      (CTS.initial (Shape.table toy) (Weave.input (gated 2 h 3 w seed))) := by
  rw [alternative pulse g,or_iff_left endless]

end Rule30.ForwardLoom.B67.Parity
