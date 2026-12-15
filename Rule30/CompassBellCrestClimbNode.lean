import Rule30.CompassBellCrestClimbPath

/-!
A live key names exactly one parent and one next digit.
The proof works also past a first mark. This is a property
of padded scans, which are total on frames.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path
open Plan (Target Slot erase pack)
open Pulse (Word)
open Aligned (roots)

def charge (w : Word) : Nat → Phase → Int
  | 0 => amount
  | d+1 => tone (clock w d).1

variable {w : Word} {d : Nat}

theorem transferred (h : (start w).val%7=0 ∨ d=0) :
    tagged (charge w (d+1)) (current w (d+1))=
      (tagged (charge w d) (current w d)).flatMap (children (clock w d).1 (transform w d)) := by
  rw [show current w (d+1)=target.advance (current w d) from Aligned.more ..,
    show charge w (d+1)=tone (clock w d).1 from rfl]
  apply flagged
  · cases d with
    | zero => rfl
    | succ d => exact scaleZero _
  · cases d with
    | zero => exact raw _ _
    | succ d =>
      obtain ⟨u,b,_,e⟩ := phases (h.resolve_right (by omega)) d
      rw [rootsOf b];exact valid _ e _
  rw [←show current w (d+1)=target.advance (current w d) from Aligned.more ..,
    ←phaseCorrect,phaseAt,if_pos (by omega)]

theorem node (h : (start w).val%7=0 ∨ d≤1) (i : Nat) :
    (tagged (charge w d) (current w d))[i]?.getD none=path w d i := by
  induction d generalizing i with
  | zero => exact beginAt _ _
  | succ d ih =>
    rw [transferred (by omega),lookup,path,ih (by omega)]

theorem untag (u : List Key) (i : Nat) :
    (u.map strip)[i]?.getD none=strip (u[i]?.getD none) := by
  rw [List.getElem?_map]
  cases u[i]? <;> rfl

theorem actual (h : (start w).val%7=0 ∨ d≤2) (i : Nat) :
    (current w d).cells[i]?.getD none=strip (path w d i) := by
  cases d with
  | zero =>
    rw [←node (by omega),tagged,←untag,erased]
  | succ d =>
    rw [show current w (d+1)=target.advance (current w d) from Aligned.more ..]
    change (target.scan (current w d).q (current w d).cells).cells[i]?.getD none=_
    rw [bare (clock w d).1 (transform w d) (charge w d) _ 0 _,untag,lookup,path]
    rw [←node (w:=w) (d:=d) (by omega)]
    rfl

def slot (w : Word) (d i : Nat) :=
  if (start w).val%7=0 ∨ d≤2 then strip (path w d i) else none

theorem cell (w : Word) (d i : Nat) :
    (current w d).cells[i]?.getD none=slot w d i := by
  rw [slot]
  split
  · rename_i h;exact actual h i
  rename_i h
  obtain ⟨k,rfl⟩ : ∃ k,d=k+3 := ⟨d-3,by omega⟩
  exact emptyAt (cleared (w:=w) (by omega) k).2 i

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path
