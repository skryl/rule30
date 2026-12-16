import Rule30.TrackChimeFrostFlightPointTime

/-! A stop is one high on the selected eastern cell. No
other raw observations enter the controller. The clock and
station address calculation are external. -/
namespace Rule30.TrackChime.Frost.Flight.Point
open HiddenTile.Ivy.Fifo (Word)
open Stencil (readPair pairAt instant receiver)
open HiddenTile.Ivy.Fifo (line cursor)
set_option Elab.async false
set_option maxHeartbeats 500000

def Output (P : CTS.Program) (x : Row) (init : Memo) (t : Nat) (a : Int) :=
  (∃i n q,Visit P x init i n q ∧ t=instant i n (attempt q) ∧
    a=Stencil.receiver i t+1) ∧ run x t a=true

variable {P : CTS.Program} {w : Word} {i n : Nat} {init : Memo}

theorem selectedCell (e : start w init) {t : Nat} {a : Int} (s : Output P (seed w) init t a) :
    ∃i n q,Visit P (seed w) init i n q ∧ line P w i=[] ∧
      t=instant i n (attempt q) ∧ a=Stencil.receiver i t+1 := by
  rcases s with ⟨⟨i,n,q,v,rfl,rfl⟩,l⟩
  obtain ⟨_,rfl,_⟩ := valid e v
  exact ⟨i,_,q,v,(Stencil.singleCell (Online.atStart ..) _).mp l,rfl,rfl⟩

theorem unique (e : start w init) {t u : Nat} {a b : Int}
    (s : Output P (seed w) init t a) (h : Output P (seed w) init u b) :
    t=u ∧ a=b := by
  obtain ⟨i,n,q,g,v,rfl,rfl⟩ := selectedCell e s
  obtain ⟨j,m,r,k,z,rfl,rfl⟩ := selectedCell e h
  by_cases l : i<j
  · exact (Online.live _ _ _ (valid e k).1 _ l v).elim
  by_cases l : j<i
  · exact (Online.live _ _ _ (valid e g).1 _ l z).elim
  have y : i=j := by omega
  subst j
  obtain ⟨rfl,rfl⟩ := determined e g k
  exact ⟨rfl,rfl⟩

theorem correct (e : start w init) (P : CTS.Program) :
    (∃t a,Output P (seed w) init t a) ↔ Halts CTS.next CTS.halted (CTS.initial P w) := by
  constructor
  · rintro ⟨t,a,s⟩
    obtain ⟨i,_,_,_,l,_⟩ := selectedCell e s
    exact ⟨i,l⟩
  intro h
  obtain ⟨c,v⟩ := (Online.correct P w).mpr h
  obtain ⟨i,s,y,_⟩ := Online.provenance _ _ _ v
  have walk (j : Nat) (l : j≤i) : ∃n q,Visit P (seed w) init j n q := by
    induction j with
    | zero => exact ⟨_,_,.initial⟩
    | succ j ih =>
      obtain ⟨_,_,g⟩ := ih (by omega)
      exact step e g (Online.live _ _ _ s _ l)
  obtain ⟨n,q,g⟩ := walk i (by omega)
  obtain ⟨_,rfl,_⟩ := valid e g
  exact ⟨_,_,⟨i,_,q,g,rfl,rfl⟩,(Stencil.singleCell (Online.atStart P w i) _).mpr y⟩

variable {r : Nat} (p : Fin r → Two.Instr (Fin r)) (s : Two.Config (Fin r))

theorem universal :
    (∃t a,Output Penta.Fixed.source (seed (Penta.Fixed.input p s)) none t a) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (correct (emptyStart _) _).trans (Penta.Fixed.correct p s)

theorem sized :
    (∃t a,Output Penta.Fixed.source (seed (Penta.Fixed.input p s))
      (some (8^(Penta.Fixed.input p s).length)) t a) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (correct (sizeStart _) _).trans (Penta.Fixed.correct p s)

end Rule30.TrackChime.Frost.Flight.Point
