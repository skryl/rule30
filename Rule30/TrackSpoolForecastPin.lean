import Rule30.TrackSpoolForecastLead
import Rule30.TrackSpoolHeraldReload

/-!
A single selected literal is exactly the requested next control
letter at every operation. This includes the all-zero tail after
halting. It applies equally to the algebraic substitution and to
any sequence of displays that re-supplies its output as input.
-/
namespace Rule30.TrackSpool.Forecast
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
open Herald (strip depth written)
set_option Elab.async false
set_option maxHeartbeats 800000

def times (P u : Word) (n : Nat) := iterateSource (written P) u n

theorem zero_read (k j : Nat) : (strip (Z k))[j]?≠some true := by
  rw [Herald.retained]
  simp [Z,List.getElem?_replicate]

theorem zeros (k : Nat) : ∃n,strip (Z k)=Z n := by
  refine ⟨(strip (Z k)).length,?_⟩
  apply List.ext_getElem
  · rw [Z_length]
  intro j l _
  have q := zero_read k j
  rw [List.getElem?_eq_getElem l] at q
  simp only [Z,List.getElem_replicate]
  cases b : (strip (List.replicate k false))[j] with
  | false => rfl
  | true => exact False.elim (q (congrArg some b))

theorem quiet (P : Word) (n k j : Nat) : (strip (times P (Z k) n))[j]?≠some true := by
  induction n generalizing k with
  | zero => exact zero_read k j
  | succ n ih =>
    obtain ⟨m,g⟩ := zeros k
    have s : written P (Z k)=Z m := by rw [written,g,Alphabet.zero_emit]
    rw [times,iterateSource,s]
    exact ih m

variable {α : Type} (a : Alphabet α) (c : Controller α)
  (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
  {w : List α} {u : Word}

include ne

theorem nextLetter (g : Ready c w) (f : Front a c w u) (x : α) :
    (strip u)[address a x]?=some true ↔ (Track.step c w)[0]?=some x := by
  have h := (projection a c ne g f).2
  split at h
  next e =>
    obtain ⟨k,b⟩ := h
    rw [b,Track.step,e];simp [Z,List.getElem?_replicate]
  obtain ⟨y,ys,v,q,_,z⟩ := h
  rw [z,pin a c y v (address a x) (a.inside _),q]
  constructor
  · intro d
    have r := a.injective (.shadow x) (.shadow y) d
    cases r;rfl
  intro d
  cases Option.some.inj d
  rfl

theorem every (safe : Weave.Counter.Safe c w) (f : Front a c w u) (x : α) (n : Nat) :
    (strip (times (a.program c) u n))[address a x]?=some true ↔
      (iterateSource (Track.step c) w (n+1))[0]?=some x := by
  induction n generalizing w u with
  | zero => exact nextLetter _ _ ne (safe 0 (awake a c f)) f x
  | succ n ih =>
    have g : Ready c w := safe 0 (awake a c f)
    rw [times,iterateSource,iterateSource]
    by_cases h : kind c w=.halt
    · have k := (projection a c ne g f).2
      rw [if_pos h] at k
      obtain ⟨l,q⟩ := k
      rw [Track.step,h,Herald.blank,written,q,Alphabet.zero_emit]
      exact iff_of_false (quiet _ _ _ _) (by simp)
    exact ih (fun i => safe (i+1)) (returns _ _ ne g f h)

end Rule30.TrackSpool.Forecast
