import Rule30.CompassBellCrestDial

/-!
Allow several independent comparisons during a source pass.
Their number in a live pass is measured from the current frame.
Only a finite number of complete lines is installed. Later ages
are available from the receiver after its program ends.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial

def Quiet (u : Stream) := ∀ z∈u,z.1=z.2

theorem quiet_iff (u : Stream) : Quiet u ↔ Live u u.length := by
  constructor
  · intro h i l
    rw [Equal,test,List.getElem?_eq_getElem l,Option.getD_some]
    exact h _ (List.getElem_mem l)
  intro h z l
  obtain ⟨i,b,rfl⟩ := List.mem_iff_getElem.mp l
  have g := h i b
  rwa [Equal,test,List.getElem?_eq_getElem b,Option.getD_some] at g

theorem quiet_append (u v : Stream) : Quiet (u++v) ↔ Quiet u ∧ Quiet v := by
  simp [Quiet,List.mem_append,or_imp,forall_and]

theorem unchanged (u v : Stream) (l : Quiet u) (n : Nat) (h : n≤u.length) :
    Live (u++v) n := by
  intro i b
  have e := (quiet_iff _).mp l i (by omega)
  rwa [Equal,test,List.getElem?_append_left (by omega)]

theorem fails {u : Stream} (b : ¬Quiet u) : ∃ i<u.length,¬Equal u i := by
  apply Classical.byContradiction
  intro h
  exact b ((quiet_iff u).mpr
    (fun i l => Classical.byContradiction (fun e => h ⟨i,l,e⟩)))

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Aligned (frame Before First)
open Dial (Stream Quiet)

structure Series (p : Target) where
  batches : Word → Nat
  line : Word → Nat → Stream
  width : p.Frame → Nat
  positive : ∀ s,0<width s
  started : ∀ w,0<batches w
  occupied : ∀ w d,0<(line w d).length
  aligned : ∀ w d,Before p (p.start w) d →
    (line w d).length=width (frame p (p.start w) d)
  current : ∀ w d,Before p (p.start w) d →
    (Quiet (line w d) ↔ ¬p.reports (frame p (p.start w) d))
  early : ∀ w d,First p (p.start w) d → d<batches w

namespace Series

variable {p : Target} (a : Series p)

def lines (w : Word) : Nat → Stream
  | 0 => []
  | d+1 => lines w d++a.line w d

def tests (w : Word) := a.lines w (a.batches w)
def elapsed (w : Word) (d : Nat) := (a.lines w d).length

theorem next (w : Word) (d : Nat) :
    a.elapsed w (d+1)=a.elapsed w d+(a.line w d).length := by
  rw [elapsed,elapsed,lines,List.length_append]

theorem grows (w : Word) {d n : Nat} (l : d<n) : a.elapsed w d<a.elapsed w n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [next]
    have := a.occupied w n
    by_cases t : d=n
    · rw [t];omega
    have := ih (by omega)
    omega

theorem lead (w : Word) {d n : Nat} (l : d≤n) : ∃ v,a.lines w n=a.lines w d++v := by
  induction n with
  | zero => rw [show d=0 by omega];exact ⟨[],by simp⟩
  | succ n ih =>
    by_cases e : d=n+1
    · rw [e];exact ⟨[],by simp⟩
    obtain ⟨u,g⟩ := ih (by omega)
    exact ⟨u++a.line w n,by rw [lines,g,List.append_assoc]⟩

end Series
end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
