import Rule30.TrackChimeFrostFlightGaugeFlatWalk

namespace Rule30.TrackChime.Frost.Flight.Gauge.Flat
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

/-! The alarm is a selected change of two consecutive diagonal
cells. Selecting the correct diagonal interval remains external. -/

def Event (P : CTS.Program) (x : Row) (s : Nat) (a : Int) :=
  ∃e i d,Active P x e i d s ∧ a=e+↑s-↑d ∧ read x e d s=none

theorem change (x : Row) (e : Int) (d s : Nat) :
    read x e d s=none ↔ ∃u<span d,cell x e (s+u) d≠cell x e (s+u+1) d := by
  rw [missing]
  constructor
  · intro y
    apply Classical.byContradiction
    intro z
    apply y
    intro u l
    induction u with
    | zero => rfl
    | succ u ih =>
      have v : cell x e (s+u) d=cell x e (s+u+1) d := by
        apply Classical.byContradiction
        exact fun a => z ⟨u,by omega,a⟩
      exact v.symm.trans (ih (by omega))
  rintro ⟨u,h,y⟩ l
  exact y ((l u (by omega)).trans (l (u+1) h).symm)

theorem actual {P : CTS.Program} {x : Row} {s : Nat} {a : Int}
    (h : Event P x s a) :
    ∃e i d,Active P x e i d s ∧ a=e+↑s-↑d ∧
      ∃u<span d,run x (s+u) (a+↑u)≠run x (s+u+1) (a+↑u+1) := by
  obtain ⟨e,i,d,p,rfl,y⟩ := h
  obtain ⟨u,l,z⟩ := (change ..).mp y
  refine ⟨e,i,d,p,rfl,u,l,?_⟩
  rw [cell,cell,show e+↑(s+u:Nat)-↑d=e+↑s-↑d+↑u by omega,
    show e+↑(s+u+1:Nat)-↑d=e+↑s-↑d+↑u+1 by omega] at z
  exact z

theorem selected (P : CTS.Program) (w : Word) (s : Nat) (a : Int) :
    Event P (Ribbon.row w) s a ↔
    ∃i,Online.Good P w i ∧ line P w i=[] ∧
      s=5*unitAt i ∧ a=Ribbon.edge w+↑s-↑(Ribbon.depth i) := by
  constructor
  · rintro ⟨e,i,d,h,rfl,z⟩
    obtain ⟨g,rfl⟩ := (arms ..).mp h
    obtain ⟨rfl,y,rfl⟩ := sound g
    rw [launch,decode (Online.atStart ..),List.head?_eq_none_iff] at z
    exact ⟨i,y,z,Split.emptyTime _ _ _ z,rfl⟩
  rintro ⟨i,g,l,rfl,rfl⟩
  rw [←Split.emptyTime _ _ _ l]
  refine ⟨_,i,_,(arms ..).mpr ⟨available g,rfl⟩,rfl,?_⟩
  rw [launch,decode (Online.atStart ..),l];rfl

theorem unique {P : CTS.Program} {w : Word} {s t : Nat} {a b : Int}
    (h : Event P (Ribbon.row w) t a) (g : Event P (Ribbon.row w) s b) : t=s ∧ a=b := by
  obtain ⟨i,p,z,rfl,rfl⟩ := (selected ..).mp h
  obtain ⟨j,q,y,rfl,rfl⟩ := (selected ..).mp g
  by_cases l : i<j
  · exact (Online.live _ _ _ q _ l z).elim
  by_cases k : j<i
  · exact (Online.live _ _ _ p _ k y).elim
  rw [show i=j by omega];exact ⟨rfl,rfl⟩

theorem correct (P : CTS.Program) (w : Word) :
    (∃s a,Event P (Ribbon.row w) s a) ↔ Halts CTS.next CTS.halted (CTS.initial P w) := by
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨i,_,e,_⟩ := (selected ..).mp h
    exact ⟨i,e⟩
  intro h
  obtain ⟨_,y⟩ := (Online.correct ..).mpr h
  obtain ⟨i,g,r,_⟩ := Online.provenance _ _ _ y
  exact ⟨_,_,(selected ..).mpr ⟨i,g,r,rfl,rfl⟩⟩

theorem universal {r : Nat} (p : Fin r → Two.Instr (Fin r)) (s : Two.Config (Fin r)) :
    (∃t a,Event Penta.Fixed.source (Ribbon.row (Penta.Fixed.input p s)) t a) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (correct _ _).trans (Penta.Fixed.correct p s)

end Rule30.TrackChime.Frost.Flight.Gauge.Flat
