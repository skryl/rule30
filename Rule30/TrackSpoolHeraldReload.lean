import Rule30.TrackSpoolHeraldDisplay

/-!
A deliberately external interface. Read the X display, install its
selected letters on a NEW board, repeat. These definitions contain
no controller table, branch, simulated halt test or source stepping.
The copying, compaction, addressing and new installations are real
work. In particular this is not an unbounded single Rule 30 orbit.
-/
namespace Rule30.TrackSpool.Herald
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track LampStop TritLatch
open Weave.Counter (Safe)
set_option Elab.async false
set_option maxHeartbeats 840000

def reload (P u : Word) : Nat → Word
  | 0 => u
  | n+1 => reload P (readout P u) n

def report (P u : Word) (n : Nat) :=
  pulse.eventually (board P (reload P u n))

def byBoard (P u : Word) (n : Nat) := ∃j,j≤n ∧ report P u j

theorem firstBoard (P u : Word) : byBoard P u 0 ↔ report P u 0 := by
  simp [byBoard]

theorem more (P u : Word) (n : Nat) :
    byBoard P u (n+1) ↔ report P u 0 ∨ byBoard P (readout P u) n := by
  constructor
  · rintro ⟨j,e,h⟩
    cases j
    · exact Or.inl h
    next j => exact Or.inr ⟨j,by omega,h⟩
  rintro (h|⟨j,e,h⟩)
  · exact ⟨0,Nat.zero_le _,h⟩
  exact ⟨j+1,by omega,h⟩

variable {α : Type} (a : Alphabet α) (c : Controller α)
  (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
  {w : List α} {u : Word}

theorem blank (k : Nat) : iterateSource (Track.step c) [] k=[] := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

include ne

theorem byTime (safe : Safe c w) (f : Frames a c w u) (n : Nat) :
    byBoard (a.program c) u n ↔ iterateSource (Track.step c) w (n+1)=[] := by
  induction n generalizing w u with
  | zero =>
    have g : Ready c w := safe 0 (awake a c f)
    rw [firstBoard]
    change pulse.eventually (board (a.program c) u) ↔ Track.step c w=[]
    rw [stops a c ne g f]
    constructor
    · intro h;rw [Track.step,h]
    intro h
    exact Classical.byContradiction fun l => awake a c (release a c ne g f l) h
  | succ n ih =>
    have g : Ready c w := safe 0 (awake a c f)
    have h : report (a.program c) u 0 ↔ kind c w=.halt := stops a c ne g f
    rw [more,h,iterateSource]
    by_cases j : kind c w=.halt
    · rw [Track.step,j,blank];simp [j]
    rw [or_iff_right j]
    exact ih (fun i => safe (i+1)) (release a c ne g f j)

theorem external (safe : Safe c w) (f : Frames a c w u) :
    (∃n,report (a.program c) u n) ↔ Halts (Track.step c) (·=[]) w := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n+1,(byTime a c ne safe f n).mp ⟨n,Nat.le_refl _,h⟩⟩
  rintro ⟨n,h⟩
  cases n
  · exact False.elim (awake a c f h)
  next n =>
    obtain ⟨j,_,p⟩ := (byTime a c ne safe f n).mpr h
    exact ⟨j,p⟩

omit ne in
theorem Fixed.reload_iff {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m)) :
    (∃n,report Track.Fixed.P (Fixed.word (Universal.number p s)) n) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  let t := Track.Fixed.start (Universal.number p s)
  let d := Weave.Counter.Small.machine Universal.program
  let b := Weave.Counter.Small.symbols Universal.size
  have f : Frames b d (Weave.Counter.Small.input t) (Fixed.word (Universal.number p s)) :=
    load b d (Weave.Counter.Small.present t)
  obtain ⟨safe,g⟩ := Weave.Counter.Small.correct Universal.program t
  exact (external b d (Weave.Counter.Small.nonempty _) safe f).trans (g.trans (Universal.fixed p s))

end Rule30.TrackSpool.Herald
