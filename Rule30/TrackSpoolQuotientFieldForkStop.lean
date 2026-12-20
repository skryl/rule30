import Rule30.TrackSpoolQuotientFieldForkLine
import Rule30.LampStopOctaveResume

/-!
An optional physical terminator. Use the same fixed detector on every
input length and at all ages. There is a single possible alarm date,
determined by the lengths alone. A fresh assignment at the visit or a
one-site edit of the computed output reruns all subsequent gates with
the new decision, including the alarm.
-/
namespace Rule30.TrackSpool.Quotient.Field.Fork
open LampStop.Octave
open Grid.Revisit.PhaseCounter.Dock (date)
open HiddenTile.Register (detector)
open HiddenTile.Relay (put)

def terminal (D : Nat) := origin D 2+315
def cap (D : Nat) := placePart .ba (terminal D) (west D [.s23,.s12])
def port (D n : Nat) := terminal D+drift*↑n
def Stock (x : Row) (D : Nat) (q : Bool) (v : Program) :=
  Waiting x (port D v.length) q (line (port D v.length) v (cap D))

variable {D t k : Nat} {z x : Row} {q b : Bool} {g : Table} {u v : Program}

theorem report (h : Stock (run z t) D q v)
    (e : ticks v.length+14986+t+k=D) (s : Nat) :
    detector.fires (run z s) ↔ s+k=date D ∧ eval q v=true := by
  have a := advance h
  rw [show site (port D v.length) v.length=terminal D by unfold port site;omega,
    ←run_add] at a
  have l := a.2
  unfold cap at l
  obtain ⟨c,d⟩ := pass (a:=.ba) a.1 l
  rw [show Part.ba.port (terminal D)=origin D 2 by simp only [Part.port,Part.cost,terminal];omega,
    ←run_add] at c d
  rw [resume (k:=k) (v:=[.s23,.s12]) (t:=t+ticks v.length+879)
    (i:=incoming (eval q v)) (by simp only [List.length_cons,List.length_nil];omega) c d]
  exact and_congr_right fun _ => (by decide : ∀r,execute [.s23,.s12] (incoming r)=1 ↔ r=true) _

theorem tail (h : Stock x D q (u++v)) :
    Stock (run x (ticks u.length)) D (eval q u) v := by
  have a := cut h
  rw [show site (port D (u++v).length) u.length=port D v.length by
    rw [List.length_append];unfold port site drift;omega] at a
  exact a

theorem watch (h : Stock (run z t) D q v) (e : ticks v.length+14986+t=D) (s : Nat) :
    detector.fires (run z s) ↔ s=date D ∧ eval q v=true := report h (k:=0) e s

theorem local_read (h : Stock x D q (u++(g,b)::v)) :
    let k := ticks u.length
    let i := port D (v.length+1)
    run x k i=eval q u ∧ run x k (i-19)=b ∧
    run x (k+emit) (point i)=g (run x k i) (run x k (i-19)) ∧
    run x (k+period) (i-drift)=run x (k+emit) (point i) := by
  have a := trace h
  rw [show site (port D (u++(g,b)::v).length) u.length=port D (v.length+1) by
    rw [List.length_append,List.length_cons];unfold port site drift;omega] at a
  exact a

theorem set (h : Stock x D q (u++(g,b)::v)) (d : Bool) :
    Stock (put (run x (ticks u.length)) (port D (v.length+1)-19) d) D
      (eval q u) ((g,d)::v) := by
  have a := (fresh h d).2
  rw [show site (port D (u++(g,b)::v).length) u.length=port D (v.length+1) by
    rw [List.length_append,List.length_cons];unfold port site drift;omega] at a
  exact a

theorem alternate (h : Stock x D q (u++(g,b)::v)) :
    let i := port D (v.length+1)
    let y := run x (ticks u.length)
    (∀r,trial y i r≠run y emit r ↔ r=point i) ∧
      Stock (run (trial y i) 15042) D (!(g (eval q u) b)) v := by
  have a := steer h
  rw [show site (port D (u++(g,b)::v).length) u.length=port D (v.length+1) by
    rw [List.length_append,List.length_cons];unfold port site drift;omega] at a
  dsimp only at a
  rw [show port D (v.length+1)-drift=port D v.length by unfold port drift;omega] at a
  exact a

theorem reassigned (h : Stock (run z t) D q (u++(g,b)::v))
    (e : ticks (u++(g,b)::v).length+14986+t=D) (d : Bool) (s : Nat) :
    let y := run (run z t) (ticks u.length)
    let i := port D (v.length+1)
    detector.fires (run (put y (i-19) d) s) ↔
      s+(t+ticks u.length)=date D ∧ eval (g (eval q u) d) v=true := by
  have a := set h d
  exact report (t:=0) a (by
    rw [List.length_append,List.length_cons] at e
    rw [List.length_cons]
    unfold ticks period at e ⊢
    omega) s

theorem toggled (h : Stock (run z t) D q (u++(g,b)::v))
    (e : ticks (u++(g,b)::v).length+14986+t=D) (s : Nat) :
    let y := run (run z t) (ticks u.length)
    let i := port D (v.length+1)
    detector.fires (run (trial y i) s) ↔
      s+(t+ticks u.length+emit)=date D ∧ eval (!(g (eval q u) b)) v=true := by
  exact report (alternate h).2 (by
    rw [List.length_append,List.length_cons] at e
    unfold ticks period at e ⊢
    unfold emit
    omega) s

end Rule30.TrackSpool.Quotient.Field.Fork
