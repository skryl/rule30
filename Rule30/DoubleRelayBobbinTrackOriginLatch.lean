import Rule30.DoubleRelayBobbinTrackOriginChecksum
import Rule30.DoubleRelayBobbinTrackLatchScript

/-! On the fixed eight-rule latch, every terminal return after the first suffices to recover the entire original input from two fixed columns before the next return. The test does not use the terminal word. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Origin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
set_option Elab.async false

def singleton : Word := Weave.input [false]

variable {p : CTS.Program} {w v : Word} {s t n m : Nat}

theorem count_bound (c : CTS.Config p) (n : Nat) :
    c.tape.length≤n+(iterateSource CTS.next c n).tape.length := by
  induction n generalizing c with
  | zero => rw [Nat.zero_add];exact Nat.le_refl _
  | succ n ih =>
    have d := ih (CTS.next c)
    have k : c.tape.length≤(CTS.next c).tape.length+1 := by
      rw [CTS.next]
      cases h : c.tape with
      | nil => simp
      | cons b v => cases b <;> simp
    rw [iterateSource]
    omega

theorem current (a : Contact.sensor (Queue.data p).length ((Queue.code p).row w) n t)
    (q : p.size=8) :
    Appears p w singleton n t ∧ w.length≤n+8 := by
  have o : Contact.Open p.size (Queue.data p).length ((Queue.code p).row w) n t := by
    rw [q]
    exact a.2.1
  have d := (o.inspect singleton).mp a.2.2
  have g := opening o
  have l := count_bound (CTS.initial p w) n
  rw [d] at g l
  exact ⟨g,l⟩

theorem ordered (a : Appears p w v n s) (b : Appears p w v m t) (d : n<m) :
    s<t := by
  have u := date_iff.mp a
  have e := date_iff.mp b
  have r := stage_growth p v d
  have g := period_room p w
  omega

def span (s t : Nat) := (t-s+6)/7

theorem listen (a : Appears p w v n s) (b : Appears p w v m t) (d : n<m)
    (u : w.length≤n) :
    rankOf p (sample p w s (span s t))=n ∧ priorOf p (sample p w s (span s t))=w := by
  have h := (room a b (ordered a b d)).2
  have f := initial_segment a (show s<span s t by unfold span;omega)
  rw [List.take_of_length_le u] at f
  exact f

namespace Fixed

open Latch.Script (program tape)
variable {r : Nat} (q : Bobbin.Script.Table r) (c : Bobbin.Script.State r)

def install := (code program).row (tape q c)

def heard (x : Row) :=
  ∃t,pulse x t=true ∧ ∃n s,Contact.sensor (Queue.data program).length (station x t) n s

theorem machine :
    heard (install q c) ↔ Halts (Two.step q) (Two.stopped q) c :=
  (gated program (tape q c) (fun y =>
    ∃n s,Contact.sensor (Queue.data program).length y n s)).trans (Latch.Script.moving q c)

theorem returns (e : Halts (Two.step q) (Two.stopped q) c) :
    ∃j,∀i,∃s t,s<t ∧
      Contact.sensor (Queue.data program).length (Latch.Script.board q c) (j+40*i) s ∧
      Contact.sensor (Queue.data program).length (Latch.Script.board q c) (j+40*i+40) t ∧
      rankOf program (sample program (tape q c) s (span s t))=j+40*i ∧
      priorOf program (sample program (tape q c) s (span s t))=tape q c := by
  obtain ⟨k,h⟩ := (Latch.Script.recurring q c).mpr e
  obtain ⟨a,z⟩ := (h 0).mpr rfl
  have l := (current (p:=program) (w:=tape q c) z rfl).2
  refine ⟨k+40,fun i => ?_⟩
  obtain ⟨s,b⟩ := (h (40+40*i)).mpr (by omega)
  obtain ⟨t,f⟩ := (h (40+40*i+40)).mpr (by omega)
  rw [show k+(40+40*i)=k+40+40*i by omega] at b
  rw [show k+(40+40*i+40)=k+40+40*i+40 by omega] at f
  have u := (current (p:=program) (w:=tape q c) b rfl).1
  have y := (current (p:=program) (w:=tape q c) f rfl).1
  exact ⟨s,t,ordered u y (by omega),b,f,listen u y (by omega) (by omega)⟩

end Fixed

end Rule30.DoubleRelay.Bobbin.Track.Origin
