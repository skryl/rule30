import Rule30.DoubleRelayBobbinTrackSevenSparePair

/-! Exact response to the actual contact sequence. Any proposed
source may serve the contacts in order with phase-preserving delays. -/
namespace Rule30.TrackChime.Seven.Spare
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open ForwardLoom.B75.Diagonal (data enable agrees)
open Wheel (Phase phase date)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 2000000
open Wheel (edge routedEdge trace Routed Link sent Supplies receive)

def Match (a b : Nat) (p : Nat → Prop) (i j : Nat) :=
  adjacent p i j ∧ i%7=a ∧ j%7=b

def Twice (a b : Nat) (p : Nat → Prop) :=
  ∃i j k l,Match a b p i j ∧ Match a b p k l ∧ j<l

variable {a b n i j : Nat} {p q : Nat → Prop} {f : Nat → Nat} {x : Row}

theorem recognized (d : a≠b) (u : Nat → Bool) :
    (∃n,scan (pair a b) u n=4) ↔ Twice a b (trace u) := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨l,_,bl,rl,⟨k,kl,bk,rk,sk⟩,j,jl,bj,rj,i,ij,bi,ri,si⟩ :=
      (correct d u n).2.1.mp h
    exact ⟨_,_,_,_,⟨(edge ..).mpr ⟨bi,ij,bj,si⟩,ri,rj⟩,
      ⟨(edge ..).mpr ⟨bk,kl,bl,sk⟩,rk,rl⟩,by unfold date;omega⟩
  rintro ⟨i,j,k,l,⟨e,x,y⟩,⟨h,v,w⟩,m⟩
  obtain ⟨i,_,rfl⟩ := e.1
  obtain ⟨j,_,rfl⟩ := e.2.2.1
  obtain ⟨k,_,rfl⟩ := h.1
  obtain ⟨l,_,rfl⟩ := h.2.2.1
  obtain ⟨bi,ij,bj,si⟩ := (edge ..).mp e
  obtain ⟨bk,kl,bl,sk⟩ := (edge ..).mp h
  unfold date at m
  exact ⟨l+1,(correct d u _).2.1.mpr ⟨l,by omega,bl,w,⟨k,kl,bk,v,sk⟩,
    j,by omega,bj,y,i,ij,bi,x,si⟩⟩

theorem Match.send (g : Routed p q f) (e : Match a b p i j) : Match a b q (f i) (f j) :=
  ⟨(routedEdge g e.1.1 e.1.2.2.1).mpr e.1,(g.phase e.1.1).trans e.2.1,
   (g.phase e.1.2.2.1).trans e.2.2⟩

theorem Match.unpack (g : Routed p q f) (e : Match a b q i j) :
    ∃s t,f s=i ∧ f t=j ∧ Match a b p s t := by
  obtain ⟨s,r,rfl⟩ := (g.exactly i).mp e.1.1
  obtain ⟨t,h,rfl⟩ := (g.exactly j).mp e.1.2.2.1
  exact ⟨s,t,rfl,rfl,(routedEdge g r h).mp e.1,(g.phase r).symm.trans e.2.1,
    (g.phase h).symm.trans e.2.2⟩

theorem transport (g : Routed p q f) : Twice a b q ↔ Twice a b p := by
  constructor
  · rintro ⟨_,_,_,_,r,s,e⟩
    obtain ⟨i,j,rfl,rfl,x⟩ := r.unpack g
    obtain ⟨k,l,rfl,rfl,y⟩ := s.unpack g
    exact ⟨i,j,k,l,x,y,Wheel.reflects g x.1.2.2.1 y.1.2.2.1 e⟩
  rintro ⟨_,_,_,_,r,s,e⟩
  exact ⟨_,_,_,_,r.send g,s.send g,g.ordered r.1.2.2.1 s.1.2.2.1 e⟩

theorem own (d : a≠b) (g : Armed (pair a b) x) (dense : Bool) :
    (∃t,test count dense x t) ↔ Twice a b (trace (data x)) :=
  (detected g (fun _ _ => rfl) _).trans (recognized d _)

theorem read (d : a≠b) (g : Armed (pair a b) x) (l : Link p f)
    (e : Supplies x (sent p f)) (dense : Bool) :
    ((∃t,test count dense x t) ↔ Twice a b p) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔ Twice a b p) := by
  obtain ⟨u,v,h⟩ := receive l.grid e
  rw [detected g v,repeats g v,recognized d,h,transport l.route]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Rule30.TrackChime.Seven.Spare
