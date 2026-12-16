import Rule30.PentaDifferencePin

/-! An edit at tick one can remove the first mismatch and uncover
the next one without changing any other cell. The matching tag
experiments change the corresponding left control input. -/
namespace Rule30.Penta.Slant.Difference
set_option Elab.async false

theorem nextBurst (x : Row) (t : Nat) : burst (run x 1) t ↔ burst x (1+t) := by
  simp only [burst,←run_add,←Nat.add_assoc]

theorem after (s : Stream) : rings (run (row s) 1) ↔ rings (row s) := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,(nextBurst _ t).mp h⟩
  intro e
  obtain ⟨i,h⟩ := (either s).resolve_left ((vertical s).mp e)
  refine ⟨startTime i-1,(nextBurst _ _).mpr ?_⟩
  rw [show 1+(startTime i-1)=startTime i by unfold startTime arrival;omega]
  exact h.burst

def adjust (p : Pair) (d : Bool) : Pair := (d ^^ p.2,p.2)
def replace (s t : Data) (p : Pair) (d : Bool) := s++adjust p d :: t

theorem rest (s t : Data) (p q : Pair) (i : Nat) (e : i≠s.length) :
    padded (s++p::t) i=padded (s++q::t) i := by
  unfold padded
  by_cases h : i<s.length
  · rw [List.getElem?_append_left h,List.getElem?_append_left h]
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
    show i-s.length=i-s.length-1+1 by omega]
  rfl

theorem shift (s t : Data) (p : Pair) (d : Bool) :
    set (board (s++p::t)) s.length d=run (board (replace s t p d)) 1 := by
  have g := single s.length (rest s t p (adjust p d))
    (by rw [atIndex,atIndex];rfl)
  rw [atIndex,show diff (adjust p d)=d by simp [diff,adjust]] at g
  exact g

theorem edited (s t : Data) (p : Pair) (d : Bool) :
    rings (set (board (s++p::t)) s.length d) ↔ drains (sourceWord (replace s t p d)) := by
  rw [shift,board,after]
  exact column _

theorem rewritePacket (s t : Data) (p : Pair) (d : Bool) :
    let z := set (board (s++p::t)) s.length d
    let j := gate s.length
    Slant.read (run z 150) (j+151) positions=packet (adjust p d) := by
  dsimp only
  rw [shift,←run_add,board,spatial,replace,atIndex]

theorem oldInputs (s t : Data) (p : Pair) (d : Bool) :
    let w := sourceWord (replace s t p d)
    ∃ r,tape w (w.length+18*s.length+9)=d::r := by
  have h := contact s t (adjust p d)
  rw [show diff (adjust p d)=d by simp [diff,adjust]] at h
  exact h

end Rule30.Penta.Slant.Difference
