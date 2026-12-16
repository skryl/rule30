import Rule30.FlareTrackBeatClock

/-! The phase of the one-bit encoder's output detects all and only halting computations. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Beat
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine)
set_option Elab.async false
variable {α : Type} {P u v : Word} {k h j t i : Nat} {a : Alphabet α}
  {c : Controller α} {w : List α}

variable (a : Alphabet α) (c : Controller α)
  (ne : ∀ x b,c.kind x≠.halt → c.output b x≠[])
  (safe : ∀ n,iterateSource (step c) w n≠[] → Ready c (iterateSource (step c) w n))
  (r : a.Represents c w u)

include ne safe r in
theorem clockSound (e : marks a.h (a.program c) u i) (b : i%11=10) : Halts (step c) (·=[]) w := by
  induction i using Nat.strongRecOn generalizing w u with
  | ind i ih =>
    obtain ⟨k,l,g⟩ := simulate a c ne (w:=w) (safe 0 (a.active c r)) r
    rcases g with ⟨f,_⟩ | ⟨_,f,q⟩
    · exact ⟨1,by rw [iterateSource,iterateSource,step,f]⟩
    obtain ⟨t,d,m,p⟩ := liveFewer _ l f e b
    obtain ⟨j,h⟩ := ih t d (w:=step c w) (u:=Select (a.program c) u k)
      (fun n => safe (n+1)) q m p
    exact ⟨j+1,h⟩

include ne safe r in
theorem clockComplete (e : Halts (step c) (·=[]) w) :
    trips a.h (a.program c) u := by
  rcases e with ⟨i,h⟩
  induction i generalizing w u with
  | zero => exact False.elim (a.active c r h)
  | succ i ih =>
    obtain ⟨k,l,g⟩ := simulate a c ne (w:=w) (safe 0 (a.active c r)) r
    rcases g with ⟨_,f,_⟩ | ⟨_,f,q⟩
    · subst k;exact stopClock _ l
    exact (liveClock _ l f).mpr (ih (fun n => safe (n+1)) q h)

open Weave.Counter (Program)
open Weave.Counter.Small (symbols)
variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))


def sends (t : Nat) := marks (symbols n).h (Binary.payload p) (Binary.word p s) t

theorem timed :
    (∃ t,sends p s t ∧ t%11=10) ↔ Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨q,v⟩ := Weave.Counter.Small.correct p s
  have g := (symbols n).represents (Weave.Counter.Small.machine p) (Weave.Counter.Small.present s)
  rw [←v]
  constructor
  · rintro ⟨t,h,b⟩
    exact clockSound _ _ (Weave.Counter.Small.nonempty p) q g h b
  exact clockComplete _ _ (Weave.Counter.Small.nonempty p) q g

theorem timedTag :
    (∃ t,sends p s t ∧ t%11=10) ↔
      Halts CTS.next CTS.halted (CTS.initial (Binary.source p) (Binary.input p s)) := by
  rw [Binary.correct,timed]

end Rule30.DoubleRelay.Bobbin.Track.Beat
