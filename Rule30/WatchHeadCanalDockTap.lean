import Rule30.WatchHeadCanalDockRay

/-! A successful slot identifies the tap of the actual clock.
Every bit choice at or below the prospective tap is allowed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
open Fast (Clock Top)
open Ruler (frame)

private theorem commute (x : Row) (p t : Nat) :
    run (frame x p) t=frame (run x t) p := by
  funext i
  have h := congrFun (Ruler.add x p t).symm (i-↑t)
  rw [frame,Int.sub_add_cancel,frame,show i-↑t+↑(p+t:Nat)=i+↑p by omega,
    Nat.add_comm p,run_add] at h
  exact h

private theorem transferred {x y : Row} {p : Nat} {j : Int}
    (e : Rightmost (frame x p) x j) (h : ∀ i>j, y i=x i) :
    Rightmost (frame y p) y j := by
  constructor
  · by_cases z : y j=x j
    · have a : ∀ i≥j, y i=x i := fun i hi => if k : i=j then k.symm ▸ z else h _ (by omega)
      rw [Ruler.same a p j (by omega),z]
      exact e.1
    have u := (Ruler.front (show Rightmost y x j from ⟨z,h⟩) p).1
    rw [Bool.eq_not_of_ne u,Bool.eq_not_of_ne z]
    exact fun q => e.1 (Bool.not_inj q)
  intro i l
  exact (Ruler.same (a:=i) (fun k hk => h _ (by omega)) p i (by omega)).trans
    ((e.2 i l).trans (h i l).symm)


variable {s : Deck} {u d j : Nat} {x : Row} {b : Bool}

theorem Tune.position (p : Tune s u x d b) (h : Slot s d j)
    (a : Clock) (ax : a.x=x) (ap : a.P=2) :
    a.tap j= -↑(u+d:Nat) := by
  have f := (h.suffix u).changed h.tap
  have r : Rightmost (frame (run x u) (2*2^j)) (run x u) (-↑d) :=
    transferred f (fun i hi => (p.after u).2 _ (by omega))
  have q : Rightmost (frame a.x (a.P*2^j)) a.x (a.tap j) := a.change _
  rw [ax,ap] at q
  have e := q.after u
  rw [commute] at e
  have t := e.unique r
  omega

theorem Tune.live (p : Tune s u x d b) (h : Slot s d j)
    (a : Clock) (ax : a.x=x) (ap : a.P=2) (m : Nat) (atime : a.P*m=u+d) :
    a.tap j+↑(a.P*m)=0 ∧ a.row m (a.tap j)=(!b) := by
  rw [Fast.Clock.row,frame,atime,ax,p.position h a ax ap,
    show (-↑(u+d:Nat):Int)+↑(u+d:Nat)=0 by omega]
  exact ⟨rfl,p.literal h⟩

def bottom (s : Deck) (u : Nat) : Int := -41*↑(u+s.gap+9:Nat)
structure Frame (s : Deck) (u : Nat) where
  row : Row
  even : u%2=0
  west : ∀ i< -↑(u+s.gap:Nat), row i=s.base u i
  east : ∀ i> -↑u, row i=s.base u i

namespace Frame
variable (f : Frame s u)

theorem lower : Lower f.row (bottom s u) 0 := by
  have a : Lower (run (s.base u) (u+s.gap)) 0 4 := by rw [s.restored];exact s.lock.1
  have e := (Latch.west a.west.west.west.west).west.west.west.west.west
  have q : Lower (s.base u) (bottom s u) 0 := by
    rw [show bottom s u=0-41-41-41-41-41*↑(u+s.gap:Nat)-41-41-41-41-41 by unfold bottom;omega]
    exact e.phase (by decide)
  intro i
  rw [f.west _ (by unfold bottom;omega),q]

theorem top : Top f.row (7-↑u) 11 := by
  have h : Top (run (s.base u) u) 0 1495 := by
    have h := (s.opening u).higher s.gap
    rw [s.head,show (-↑s.gap:Int)+↑s.gap=0 by omega] at h
    exact h
  have g : Top (run (s.base u) u) 7 11 := h.higher 7
  have t : Top (s.base u) (7-↑u) 11 := by
    apply Edge.recoverTop (t:=u) (s.finite u)
    intro i
    rw [frame,show (7:Int)-↑u+↑i+↑u=7+↑i by omega,g,Edge.cycling,Edge.crown,f.even]
    rfl
  intro i
  rw [f.east _ (by omega),t]

end Frame
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
