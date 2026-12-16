import Rule30.TrackChimeFrostFlightRibbonWalk

/-! A source-independent launch, on-orbit station calibration,
and one pair per command. The physical high is at a selected
spacetime address. The address controller remains external. -/
namespace Rule30.TrackChime.Frost.Flight.Ribbon
open HiddenTile.Ivy.Fifo (Word)
open Stencil (readPair pairAt instant receiver)
open HiddenTile.Ivy.Fifo (line cursor)
set_option Elab.async false
set_option maxHeartbeats 500000

def Event (P : CTS.Program) (x : Row) (T : Nat) (a : Int) :=
  ∃e B i n U s,Walk P x e B i n U ∧ Contact x e B i n T a s ∧ s.2=true

variable {P : CTS.Program} {w : Word} {T : Nat} {a : Int}

theorem actual {x : Row} (z : Event P x T a) : run x T a=true := by
  obtain ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,rfl⟩,y⟩ := z
  exact y

theorem projects (z : Event P (row w) T a) :
    ∃t, T=age w+t ∧ Point.Output P (seed w) (some (8^w.length)) t (a+13) := by
  obtain ⟨e,B,i,n,U,s,v,g,y⟩ := z
  obtain ⟨rfl,rfl⟩ := start v
  obtain ⟨rfl,rfl,rfl⟩ := (contact ..).mp g
  rw [Int.sub_add_cancel]
  exact ⟨_,rfl,⟨i,n,_,point v,rfl,rfl⟩,y⟩

theorem lifts (z : Point.Output P (seed w) (some (8^w.length)) T a) :
    Event P (row w) (age w+T) (a-13) := by
  obtain ⟨i,n,q,v,_,rfl,rfl⟩ := Point.selectedCell (Point.sizeStart _) z
  obtain ⟨U,rfl,g⟩ := ribbon v
  exact ⟨_,_,i,n,U,_,g,(contact ..).mpr ⟨rfl,rfl,rfl⟩,z.2⟩

theorem unique {t : Nat} {b : Int}
    (g : Event P (row w) T a) (y : Event P (row w) t b) :
    T=t ∧ a=b := by
  obtain ⟨s,rfl,u⟩ := projects g
  obtain ⟨v,rfl,h⟩ := projects y
  have := Point.unique (Point.sizeStart _) u h
  omega

theorem correct (P : CTS.Program) (w : Word) :
    (∃T a,Event P (row w) T a) ↔ Halts CTS.next CTS.halted (CTS.initial P w) := by
  rw [←Point.correct (Point.sizeStart w)]
  constructor
  · rintro ⟨_,_,g⟩
    obtain ⟨_,_,h⟩ := projects g
    exact ⟨_,_,h⟩
  rintro ⟨_,_,h⟩
  exact ⟨_,_,lifts h⟩

theorem universal {r : Nat} (p : Fin r → Two.Instr (Fin r)) (s : Two.Config (Fin r)) :
    (∃T a,Event Penta.Fixed.source (row (Penta.Fixed.input p s)) T a) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (correct _ _).trans (Penta.Fixed.correct p s)

end Rule30.TrackChime.Frost.Flight.Ribbon
