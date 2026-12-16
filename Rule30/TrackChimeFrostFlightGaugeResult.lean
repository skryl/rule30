import Rule30.TrackChimeFrostFlightGaugeWalk

/-! The exact same selected halt as Ribbon, with all timing
implemented by first matches. This still requires an external
reader with growing marks, profile storage and comparisons. -/
namespace Rule30.TrackChime.Frost.Flight.Gauge
open HiddenTile.Ivy.Fifo (Word)
open Ribbon (cell row edge Wake)
open HiddenTile.Ivy.Fifo (line cursor)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false
set_option maxHeartbeats 500000

def Event (P : CTS.Program) (x : Row) (T : Nat) (a : Int) :=
  ∃e i s q v,Armed P x e i s ∧ Read x e i s q T a v ∧ v.2=true

variable {P : CTS.Program} {w : Word} {T : Nat} {a : Int}

theorem actual {x : Row} (h : Event P x T a) : run x T a=true := by
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,_,_,_,rfl⟩,y⟩ := h
  exact y

theorem pinned (P : CTS.Program) (w : Word) (T : Nat) (a : Int) :
    Event P (Ribbon.row w) T a ↔
    ∃i v,Online.Good P w i ∧
      Ribbon.Contact (Ribbon.row w) (Ribbon.edge w) (age w) i (Online.start P w i) T a v ∧ v.2=true := by
  constructor
  · rintro ⟨e,i,s,q,v,h,r,y⟩
    obtain ⟨rfl,g,rfl⟩ := sound h
    exact ⟨i,v,g,((sampled (Online.atStart ..) ..).mp r).2,y⟩
  rintro ⟨i,v,g,r,y⟩
  exact ⟨_,i,_,_,v,available g,(sampled (Online.atStart ..) ..).mpr ⟨rfl,r⟩,y⟩

theorem selected (h : Event P (Ribbon.row w) T a) :
    ∃i,Online.Good P w i ∧ line P w i=[] ∧
      T=age w+Stencil.instant i (Online.start P w i) 1 ∧
      a=Stencil.receiver i (Stencil.instant i (Online.start P w i) 1)+1-13 := by
  obtain ⟨i,v,g,r,y⟩ := (pinned ..).mp h
  obtain ⟨u,z,rfl⟩ := (Ribbon.contact ..).mp r
  exact ⟨i,g,(Stencil.singleCell (Online.atStart ..) 1).mp y,u,z⟩

theorem unique {t : Nat} {b : Int}
    (h : Event P (Ribbon.row w) T a) (g : Event P (Ribbon.row w) t b) : T=t ∧ a=b := by
  obtain ⟨i,p,z,rfl,rfl⟩ := selected h
  obtain ⟨j,q,y,rfl,rfl⟩ := selected g
  by_cases l : i<j
  · exact (Online.live _ _ _ q _ l z).elim
  by_cases k : j<i
  · exact (Online.live _ _ _ p _ k y).elim
  rw [show i=j by omega];exact ⟨rfl,rfl⟩

theorem correct (P : CTS.Program) (w : Word) :
    (∃T a,Event P (Ribbon.row w) T a) ↔ Halts CTS.next CTS.halted (CTS.initial P w) := by
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨i,_,e,_⟩ := selected h
    exact ⟨i,e⟩
  intro h
  obtain ⟨_,y⟩ := (Online.correct ..).mpr h
  obtain ⟨i,g,r,_⟩ := Online.provenance _ _ _ y
  exact ⟨_,_,(pinned ..).mpr ⟨i,_,g,(Ribbon.contact ..).mpr ⟨rfl,rfl,rfl⟩,
    (Stencil.singleCell (Online.atStart ..) 1).mpr r⟩⟩

theorem sameReport (P : CTS.Program) (w : Word) (T : Nat) (a : Int) :
    Event P (Ribbon.row w) T a ↔ Ribbon.Event P (Ribbon.row w) T a := by
  have convert {t : Nat} {b : Int} (h : Ribbon.Event P (Ribbon.row w) t b) :
      Event P (Ribbon.row w) t b := by
    obtain ⟨e,B,i,n,U,v,g,l,y⟩ := h
    obtain ⟨rfl,rfl⟩ := Ribbon.start g
    obtain ⟨k,rfl,_⟩ := Point.valid (Point.sizeStart _) (Ribbon.point g)
    exact (pinned ..).mpr ⟨i,v,k,l,y⟩
  refine ⟨?_,convert⟩
  intro h
  obtain ⟨t,b,y⟩ := (Ribbon.correct ..).mpr ((correct ..).mp ⟨T,a,h⟩)
  obtain ⟨rfl,rfl⟩ := unique h (convert y)
  exact y

theorem universal {r : Nat} (p : Fin r → Two.Instr (Fin r)) (s : Two.Config (Fin r)) :
    (∃T a,Event Penta.Fixed.source (Ribbon.row (Penta.Fixed.input p s)) T a) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (correct _ _).trans (Penta.Fixed.correct p s)

end Rule30.TrackChime.Frost.Flight.Gauge
