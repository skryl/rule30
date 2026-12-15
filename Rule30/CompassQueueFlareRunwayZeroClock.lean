import Rule30.CompassQueueFlareRunwayZero

/-! A backward extension inherits the physical moving rays.
The reference age parameter is left free. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Zero
open Programs (layout reader)
open Ruler (frame)
open Fast (Clock)
open Prefix (End)

theorem backFront {x y : Row} {r i : Int} {t : Nat}
    (h : ∀ j>r,x j=y j) (e : Rightmost (run x t) (run y t) (i+↑t)) :
    Rightmost x y i := by
  have n : x≠y := by
    rintro rfl
    exact e.1 rfl
  obtain ⟨j,g⟩ := exists_rightmost n h
  have u := e.unique (g.after t)
  rwa [show i=j by omega]

theorem commute (x : Row) (t u : Nat) (i : Int) :
    run (frame x u) t i=frame (run x t) u i := by
  have h := congrFun (Ruler.add x u t).symm (i-↑t)
  rw [Ruler.frame,Int.sub_add_cancel,Nat.add_comm u t,Ruler.frame,run_add,
    Int.natCast_add,show i-↑t+(↑t+↑u)=i+↑u by omega] at h
  exact h

variable (b : Bool) (s : Tape) (d : Nat)

def host := reader (layout b s)

theorem geometry : (host b s).x=layout b s ∧ (host b s).P=2 ∧ (host b s).d=77 ∧
    (host b s).E=launch 0 (tape s) := by
  rw [host,Programs.arranged]
  cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem returns : ∀ i≥77-(↑d:Int),frame (board b s d) 2 i=board b s d i := by
  intro i l
  have e := endPoint b s d
  rw [frame,run,run,run,Rule30.step,Rule30.step,Rule30.step,Rule30.step]
  rw [show i+↑(2:Nat)-1-1=i by omega,show i+↑(2:Nat)-1+1=i+2 by omega,
    show i+↑(2:Nat)+1-1=i+2 by omega,show i+↑(2:Nat)+1+1=i+4 by omega,
    show i+↑(2:Nat)-1=i+1 by omega,show i+↑(2:Nat)+1=i+3 by omega,
    show i+↑(2:Nat)=i+2 by omega,e.2 (i+2) (by omega),e.2 (i+3) (by omega),
    e.2 (i+4) (by omega)]
  cases v : board b s d (i+1) <;> simp [localRule]
theorem position (j : Nat) :
    Rightmost (frame (board b s d) (2*2^j)) (board b s d) ((host b s).tap j-↑d) := by
  apply backFront (r:=78-↑d) (t:=d)
  · intro k l
    rw [high _ _ _ _ l,frame]
    exact (atTime b s d _).2 _ (by omega)
  rw [restored,Int.sub_add_cancel]
  have g := (host b s).change j
  rw [Clock.row,(geometry b s).1,(geometry b s).2.1] at g
  constructor
  · rw [commute,restored]
    exact g.1
  intro i h
  rw [commute,restored]
  exact g.2 i h

def prefixClock (e : Nat) : Clock where
  x := board b s d
  d := 77-↑d
  P := 2
  E := e
  H := returns b s d
  B j := (77-(host b s).tap j).toNat
  L j := by
    have h : (host b s).tap j≤77 := by
      rw [Clock.tap,(geometry b s).2.2.1]
      omega
    rw [show 77-(↑d:Int)-↑(77-(host b s).tap j).toNat=(host b s).tap j-↑d by omega]
    exact (position b s d j).1

theorem sameTap (e j : Nat) :
    (prefixClock b s d e).tap j+↑d=(host b s).tap j := by
  have f := ((prefixClock b s d e).change j).unique (position b s d j)
  omega

theorem table (e n : Nat) : (prefixClock b s d e).table n (board b s d)=
    (host b s).table n (layout b s) := by
  unfold Clock.table
  congr 1
  funext i
  rw [(geometry b s).2.1,(geometry b s).2.2.1]
  change frame (board b s d) 1 (77-↑d+1+↑i.val)=frame (layout b s) 1 (77+1+↑i.val)
  have above {x : Row} {p : Int} (h : End x p) (n : Nat) :
      frame x 1 (p+↑n)=if n=0 then true else false := by
    rw [frame]
    have m := Edge.later h 1
    split
    · rename_i z
      rw [z,Int.natCast_zero,Int.add_zero]
      exact m.1
    exact m.2 _ (by omega)
  rw [show 77-(↑d:Int)+1=78-↑d by omega,above (endPoint b s d),show (77:Int)+1=78 by decide,above (edge b s)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Zero
