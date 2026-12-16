import Rule30.ForwardLoomSpurPass

/-! The raw command latch is equivalent to two-counter halting.
The proof runs through live passes by decreasing the actual number
of raw commands, so every partial pass is covered too. -/
namespace Rule30.ForwardLoom.Spur
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {α : Type} {n : Nat} (a : Alphabet α) (c : Controller α)

def target := residue (a.h+1)

theorem distinct {k : Nat} (r : k=a.h+2 ∨ k=a.h+3) :
    residue (k+1)≠target a := by
  intro e
  have u := congrArg Fin.val e
  change (k+1)%4=(a.h+1)%4 at u
  omega

theorem long : a.program c≠[] := by
  rw [←List.length_pos_iff,a.program_length]
  exact a.size_pos c

theorem controller (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    {w : List α} {u : Word}
    (safe : ∀n,iterateSource (Track.step c) w n≠[] → Ready c (iterateSource (Track.step c) w n))
    (rel : a.Represents c w u) :
    fired (target a) (stage (a.program c) u) ↔ Halts (Track.step c) (·=[]) w := by
  constructor
  · rintro ⟨i,e⟩
    induction i using Nat.strongRecOn generalizing w u with
    | ind i ih =>
      obtain ⟨k,l,g⟩ := Beat.simulate a c ne (w:=w) (safe 0 (a.active c rel)) rel
      rcases g with ⟨z,_,_⟩ | ⟨_,d,m⟩
      · exact ⟨1,by rw [iterateSource,iterateSource,Track.step,z]⟩
      have gap := distinct a d
      have b : date (a.program c) u (k+2)<i :=
        Nat.lt_of_not_ge (fun h => live_before _ (long a c) l gap i h e)
      have pos := positive l (a.program c)
      obtain ⟨j,f⟩ := ih (i-date (a.program c) u (k+2)) (by omega)
        (w:=Track.step c w) (u:=Select (a.program c) u k) (fun n => safe (n+1)) m
        (by rw [←live _ (long a c) l gap,Nat.add_sub_of_le (by omega)];exact e)
      exact ⟨j+1,f⟩
  rintro ⟨i,e⟩
  induction i generalizing w u with
  | zero => exact False.elim (a.active c rel e)
  | succ i ih =>
    obtain ⟨k,l,g⟩ := Beat.simulate a c ne (w:=w) (safe 0 (a.active c rel)) rel
    rcases g with ⟨_,rfl,_⟩ | ⟨_,d,m⟩
    · exact ⟨_,(checked _ (long a c) l).trans (if_pos rfl)⟩
    obtain ⟨j,f⟩ := ih (fun n => safe (n+1)) m e
    exact ⟨_,(live _ (long a c) l (distinct a d) j).trans f⟩

open Weave.Counter (Program)

def control (n : Nat) := target (Weave.Counter.Small.symbols n)

def origin (p : Program (Fin n)) (s : Two.Config (Fin n)) :=
  CTS.initial (Binary.source p) (Binary.input p s)

theorem counter (p : Program (Fin n)) (s : Two.Config (Fin n)) :
    fired (control n) (origin p s) ↔ Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨safe,h⟩ := Weave.Counter.Small.correct p s
  exact (controller (Weave.Counter.Small.symbols n) _ (Weave.Counter.Small.nonempty p)
    safe (Alphabet.represents _ _ (Weave.Counter.Small.present s))).trans h

theorem raw_iff (p : Program (Fin n)) (s : Two.Config (Fin n)) :
    fired (control n) (origin p s) ↔ Halts CTS.next CTS.halted (origin p s) :=
  (counter p s).trans (Binary.correct p s).symm

end Rule30.ForwardLoom.Spur
