import Rule30.FlareTrackBeatSignal

/-! For every finite two-counter program the same lag works on every configuration and every run, including infinite computations. -/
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
theorem sound (e : hit (a.program c) u a.h i) : Halts (step c) (·=[]) w := by
  induction i using Nat.strongRecOn generalizing w u with
  | ind i ih =>
    obtain ⟨k,l,g⟩ := simulate a c ne (w:=w) (safe 0 (a.active c r)) r
    rcases g with ⟨f,_⟩ | ⟨_,f,q⟩
    · exact ⟨1,by rw [iterateSource,iterateSource,step,f]⟩
    have b := before l (by omega) e
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le b
    obtain ⟨j,h⟩ := ih t (by omega) (w:=step c w) (u:=Select (a.program c) u k)
      (fun n => safe (n+1)) q ((later _ l ..).mp e)
    exact ⟨j+1,h⟩

include ne safe r in
theorem complete (e : Halts (step c) (·=[]) w) :
    ∃i,early (a.program c) u a.h i := by
  rcases e with ⟨i,h⟩
  induction i generalizing w u with
  | zero => exact False.elim (a.active c r h)
  | succ i ih =>
    obtain ⟨k,l,g⟩ := simulate a c ne (w:=w) (safe 0 (a.active c r)) r
    rcases g with ⟨_,f,_⟩ | ⟨_,_,q⟩
    · subst k;exact ⟨_,firstEarly _ l⟩
    obtain ⟨t,b⟩ := ih (fun n => safe (n+1)) q h
    exact ⟨_,(onward _ l ..).mpr b⟩

open Weave.Counter (Program)
open Weave.Counter.Small (symbols)
variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))

theorem counter :
    (∃ t,hit (Binary.payload p) (Binary.word p s) (symbols n).h t) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨q,v⟩ := Weave.Counter.Small.correct p s
  have g := (symbols n).represents (Weave.Counter.Small.machine p) (Weave.Counter.Small.present s)
  rw [←v]
  constructor
  · rintro ⟨t,h⟩
    exact sound _ _ (Weave.Counter.Small.nonempty p) q g h
  intro h
  obtain ⟨t,f⟩ := complete _ _ (Weave.Counter.Small.nonempty p) q g h
  exact ⟨t,f.1⟩

theorem signalTime :
    (∃ t,early (Binary.payload p) (Binary.word p s) (symbols n).h t) ↔
      Halts CTS.next CTS.halted (CTS.initial (Binary.source p) (Binary.input p s)) := by
  rw [Binary.correct]
  constructor
  · rintro ⟨t,h⟩;exact (counter p s).mp ⟨t,h.1⟩
  obtain ⟨q,v⟩ := Weave.Counter.Small.correct p s
  have g := (symbols n).represents (Weave.Counter.Small.machine p) (Weave.Counter.Small.present s)
  exact fun h => complete _ _ (Weave.Counter.Small.nonempty p) q g (v.mpr h)

end Rule30.DoubleRelay.Bobbin.Track.Beat
