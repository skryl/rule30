import Rule30.TransitSpoolPulse
import Rule30.Simulation

/-!
For every command a single word on the program cells marks exactly
the time to use the two adjacent data cells. The word is independent
of every input and every scratch assignment.
-/
namespace Rule30.Transit.Spool.Table
open Ruler (frame)

variable {k n i j t w : Nat} {x : Row} (s : Table k n)

def marker (w i : Nat) : Detector where
  start := 0
  pattern := List.ofFn fun j : Fin s.width => s.program w i j.val
  nonempty := by simp [width]

theorem fires : (s.marker w i).fires x ↔ s.Mark w i x := by
  have e : (s.marker w i).fires x ↔ ∀ j : Fin s.width,
      x j.val=s.program w i j.val := by
    constructor
    · intro g j
      let d : Fin (s.marker w i).pattern.length := ⟨j.val, by
        simp only [marker,List.length_ofFn];exact j.isLt⟩
      have a := g d
      simp only [d,marker,Int.zero_add,List.get_eq_getElem,List.getElem_ofFn] at a
      exact a
    intro g d
    have q : d.val<s.width := by
      have u := d.isLt
      simp only [marker,List.length_ofFn] at u
      exact u
    simp only [marker,Int.zero_add,List.get_eq_getElem,List.getElem_ofFn]
    exact g ⟨d.val,q⟩
  rw [e]
  constructor
  · intro a j l u
    simpa only [Int.toNat_of_nonneg l] using a ⟨j.toNat,by omega⟩
  intro a j
  exact a j.val (by omega) (by have := j.isLt;omega)

theorem signal (h : s.Ready w 0 x) (l : i≤n) :
    (s.marker w i).fires (frame x t) ↔
      ∃ u, (s.marker w 0).fires (frame x u) ∧ t=u+s.tick i := by
  simp only [s.fires]
  exact s.detects h l

theorem identified (h : s.Ready w 0 x) (a : t≤s.tick n) (l : i≤n) :
    (s.marker w i).fires (frame x t) ↔ t=s.tick i := by
  rw [s.signal h l]
  constructor
  · rintro ⟨u,b,rfl⟩
    rw [s.isolated h (by omega : u≤s.tick n) (s.fires.mp b),Nat.zero_add]
  intro e
  exact ⟨0,s.fires.mpr (by rw [Ruler.origin];exact fun j p _ => h j p),
    by rw [Nat.zero_add,e]⟩

theorem recurring (h : s.Ready w 0 x) (l : i≤n) (r : Nat) :
    (s.marker w i).fires (frame x (period s.width k*r+s.tick i)) := by
  have b : Blank x s.width := by simpa only [Ruler.origin] using s.input h 0
  apply s.fires.mpr
  intro j a _
  rw [b.repeat _ _ _ j (by omega),s.reached l h j a]

theorem next (h : s.Ready w 0 x) (l : i<n) (u : w<2^n)
    (event : (s.marker w i).fires (frame x t)) :
    (s.marker w (i+1)).fires (frame x (t+s.wait i)) ∧
      Effect k (frame x t) (frame x (t+s.wait i)) (w.testBit i) := by
  have r := (s.exactMark (s.input h t)).mp (s.fires.mp event)
  rw [Ruler.add]
  exact ⟨s.fires.mpr (fun j a _ => s.moves r l j a),s.operation r u l⟩

end Rule30.Transit.Spool.Table
