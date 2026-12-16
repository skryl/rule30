import Rule30.TrackChimeSprintBoard

namespace Rule30.TrackChime.Sprint
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 2500000

/-! The prescribed strip is finite and independent of the payload
and future controller. This is a sufficient launch condition for
an isolated packet. No compatibility with a running Octet is assumed. -/

variable {x y z : Row} {b : Bool} {d j n : Nat} {r : Int}

theorem finite (h : Hop) (n : Nat) (l : r<0)
    (g : ∀i : Int,r+↑((ticks h+width h)*n:Nat)≤i → i<0 → x i=y i) :
    prepare h n x r=prepare h n y r := by
  induction n generalizing r with
  | zero => exact g _ (by rw [Nat.mul_zero];omega) l
  | succ n ih =>
    rw [prepare,prepare]
    apply same h l
    intro u a p
    exact ih p (fun i f e => g i (by rw [Nat.mul_succ];omega) e)

theorem independent (l : D*D≤d) (s : j<2)
    (a : -↑(elapsed d j+d:Nat)≤r) (p : r<0) :
    west d j y r=west d j z r := by
  apply finite near (trim d) p
  intro u c e
  apply finite far (rest d) e
  intro v f h
  apply same _ h
  intro i m b
  obtain ⟨q,w,g,k,_⟩ := geometry
  obtain ⟨o,t⟩ := endTime s
  have := budget d l
  rw [g,k] at c
  rw [q,w] at f
  rw [o,t] at m
  unfold elapsed D Q at *
  omega

/-- A finite western strip and a literal raw five-cell input. -/
def Band (x : Row) (d j : Nat) (b : Bool) :=
  Has x 0 5 (Courier.word b) ∧
  ∀i : Int,-↑(elapsed d j+d:Nat)≤i → i<0 → x i=west d j (fun _ => false) i

theorem present (l : D*D≤d) (s : j<2) (y east : Row) (b : Bool) :
    Band (row d j y b east) d j b := by
  have g := Courier.startup (west d j y) b east
  exact ⟨g.2,fun i a p => (g.1 _ p).trans (independent l s a p)⟩

theorem channel (l : D*D≤d) (s : j<2) (g : Band x d j b) :
    Has (view (run x (elapsed d j)) (-↑d)) 0 5 (Courier.word b) := by
  let v := fun i : Int => if i<0 then west d j (fun _ => false) i else x i
  have p : Courier.Port v (west d j (fun _ => false)) b := by
    refine ⟨fun i a => if_pos a,?_⟩
    intro i a
    rw [g.1 i a]
    exact (if_neg (by omega)).symm
  have q : Courier.Port (view (run v 0) 0) (west d j (fun _ => false)) b := by
    rw [run,show view v 0=v by funext i;rw [view,Int.zero_add]]
    exact p
  have f := (flight l s q).2
  rw [Nat.zero_add,Int.zero_sub] at f
  intro i a
  rw [f i a,view,view]
  apply light_cone
  intro k m _
  change (if k<0 then _ else _)=_
  split
  · exact (g.2 _ (by omega) (by assumption)).symm
  rfl

theorem transit {t : Nat} (l : D*D≤d) (s : j<2)
    (g : Band (view (run x t) r) d j b) :
    Has (view (run x (t+elapsed d j)) (r-↑d)) 0 5 (Courier.word b) := by
  have f := channel l s g
  have e : view (run (view (run x t) r) (elapsed d j)) (-↑d)=
      view (run x (t+elapsed d j)) (r-↑d) := by
    funext i
    rw [Fir.view_run,←run_add,view,view,view]
    congr 1;omega
  rwa [e] at f

end Rule30.TrackChime.Sprint
