import Rule30.WatchHeadCanalEdgeClock

/-! The literal cell meeting the stationary detector is the
address chosen in the actual moving Queue, on both histories. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge
open Ruler (frame)
open Latch (translate move)

private theorem commute (x : Row) (p t : Nat) :
    run (frame x p) t=frame (run x t) p := by
  funext i
  have h := congrFun (Ruler.add x p t).symm (i-↑t)
  rw [frame,Int.sub_add_cancel,frame,show i-↑t+↑(p+t:Nat)=i+↑p by omega,
    Nat.add_comm p,run_add] at h
  exact h

private theorem shifted {x : Row} {p : Nat} {j : Int}
    (e : Rightmost (frame x p) x j) (s : Nat) (d : Int) :
    Rightmost (frame (translate d (run x s)) p) (translate d (run x s)) (j+↑s+d) := by
  have a := e.after s
  rw [commute] at a
  constructor
  · rw [frame,move,translate,translate,Int.add_sub_cancel,
      show j+↑s+d+↑p-d=j+↑s+↑p by omega]
    exact a.1
  intro i l
  rw [frame,move,translate,translate,show i+↑p-d=i-d+↑p by omega]
  exact a.2 _ (by omega)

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

namespace Address
variable (a : Address) (u : Nat) (b : Bool)

theorem focus (age : Nat) : (a.sender u b age).tap a.j= -↑(2*u:Nat) := by
  let x := a.sender u b age
  let t := 2*u
  let p := 2*2^a.j
  have h : Rightmost (frame source p) source (reference.tap a.j) := reference.change _
  have f := shifted h a.phase a.shift
  rw [a.located,show (-↑a.shift:Int)+↑a.shift=0 by omega] at f
  have e : Rightmost (frame (run (a.anchor t) t) p) (run (a.anchor t) t) 0 := by
    rw [anchor,move,complete]
    exact f
  have g : Rightmost (frame (run x.x t) p) (run x.x t) 0 :=
    transferred e (fun i hi => a.tail t b t i (by omega))
  have q : Rightmost (frame x.x p) x.x (x.tap a.j) := x.change _
  have r := q.after t
  rw [commute] at r
  have z := r.unique g
  change x.tap a.j= -↑t
  omega

theorem activeTap (age : Nat) :
    let x := a.sender u b age
    x.tap a.j+↑(x.P*u)=0 ∧ x.row u (x.tap a.j)=(!b) := by
  intro x
  rw [show x.tap a.j= -↑(2*u:Nat) from a.focus u b age,Fast.Clock.row,frame,
    show x.P=2 from rfl,show (-↑(2*u:Nat):Int)+↑(2*u:Nat)=0 by omega]
  exact ⟨rfl,a.literal _ _⟩

end Address
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge
