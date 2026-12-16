import Rule30.TrackChimeFrostFlightGaugeSplitWalk

/-! The raw high is selected exactly on termination, without
calibration. Every candidate station still has an unconditional
high at its empty date. Selection cannot simply be dropped. -/
namespace Rule30.TrackChime.Frost.Flight.Gauge.Split
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 500000

def Event (P : CTS.Program) (x : Row) (t : Nat) (a : Int) :=
  ∃e i q v,Active P x e i t ∧ Pair x e i t q a v ∧ v.2=true

variable {P : CTS.Program} {w : Word} {t : Nat} {a : Int}

theorem actual {x : Row} (h : Event P x t a) : run x t a=true := by
  obtain ⟨_,_,_,_,_,⟨_,_,_,_,_,_,_,_,rfl⟩,y⟩ := h
  exact y

theorem emptyTime (P : CTS.Program) (w : Word) (i : Nat) (y : line P w i=[]) :
    launch P w i=5*unitAt i := by
  have g := Online.atStart P w i
  rw [y] at g
  rw [launch,clock g,Snap.pack,Nat.add_zero,Nat.mul_comm,unitAt]

theorem candidate (w : Word) (i : Nat) :
    run (Ribbon.row w) (5*unitAt i) (Ribbon.edge w+↑(5*unitAt i:Nat)-↑(east i))=true := by
  change cell (Ribbon.row w) (Ribbon.edge w) (5*unitAt i) (east i)=true
  rw [unitAt,Nat.mul_comm,east,tap];decide

def Film (x : Row) (e : Int) : Nat → Nat → Bool := fun t j => cell x e t (j+1)

theorem sameFilm (u v : Word) :
    Film (Ribbon.row u) (Ribbon.edge u)=Film (Ribbon.row v) (Ribbon.edge v) := by
  funext t j
  rw [Film,Film,Ribbon.raw _ _ _ (by omega),Ribbon.raw _ _ _ (by omega)]

theorem insufficient {H : Word → Prop} {u v : Word} (yes : H u) (no : ¬H v)
    (D : (Nat → Nat → Bool) → Prop) :
    ¬∀w,D (Film (Ribbon.row w) (Ribbon.edge w)) ↔ H w := by
  intro h
  exact no ((h v).mp ((sameFilm u v) ▸ (h u).mpr yes))

theorem selected (P : CTS.Program) (w : Word) (t : Nat) (a : Int) :
    Event P (Ribbon.row w) t a ↔
    ∃i,Online.Good P w i ∧ line P w i=[] ∧
      t=5*unitAt i ∧ a=Ribbon.edge w+↑t-↑(east i) := by
  constructor
  · rintro ⟨e,i,q,v,h,r,y⟩
    obtain ⟨rfl,g,rfl⟩ := sound ((arms ..).mp h)
    have l := (decode (Online.atStart ..) r).2.mp y
    exact ⟨i,g,l,emptyTime _ _ _ l,((literal (Online.atStart ..) ..).mp r).2.1⟩
  rintro ⟨i,g,l,rfl,rfl⟩
  rw [←emptyTime _ _ _ l]
  have v := (literal (Online.atStart P w i) _ _ _).mpr ⟨rfl,rfl,rfl⟩
  exact ⟨_,i,_,_,(arms ..).mpr (available g),v,(decode (Online.atStart ..) v).2.mpr l⟩

theorem unique {s : Nat} {b : Int}
    (h : Event P (Ribbon.row w) t a) (g : Event P (Ribbon.row w) s b) : t=s ∧ a=b := by
  obtain ⟨i,p,z,rfl,rfl⟩ := (selected ..).mp h
  obtain ⟨j,q,y,rfl,rfl⟩ := (selected ..).mp g
  by_cases l : i<j
  · exact (Online.live _ _ _ q _ l z).elim
  by_cases k : j<i
  · exact (Online.live _ _ _ p _ k y).elim
  rw [show i=j by omega];exact ⟨rfl,rfl⟩

theorem correct (P : CTS.Program) (w : Word) :
    (∃T a,Event P (Ribbon.row w) T a) ↔ Halts CTS.next CTS.halted (CTS.initial P w) := by
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨i,_,e,_⟩ := (selected ..).mp h
    exact ⟨i,e⟩
  intro h
  obtain ⟨_,y⟩ := (Online.correct ..).mpr h
  obtain ⟨i,g,r,_⟩ := Online.provenance _ _ _ y
  exact ⟨_,_,(selected ..).mpr ⟨i,g,r,rfl,rfl⟩⟩

theorem universal {r : Nat} (p : Fin r → Two.Instr (Fin r)) (s : Two.Config (Fin r)) :
    (∃T a,Event Penta.Fixed.source (Ribbon.row (Penta.Fixed.input p s)) T a) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (correct _ _).trans (Penta.Fixed.correct p s)

end Rule30.TrackChime.Frost.Flight.Gauge.Split
