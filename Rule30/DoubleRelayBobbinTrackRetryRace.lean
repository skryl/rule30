import Rule30.DoubleRelayBobbinTrackRetryRadio

/-! A timer-free verdict from one adjacent pair when the corridor
widths overlap. Arm during the quiet interval and stop at the first
departure from 00. Empty gives 01, either live branch gives 10.
A single-site veto changes every covered 01 verdict to 10. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue (Panel)
set_option Elab.async false

def Winner (x : Row) (s : Int) (right : Bool) :=
  ∃t,Dark x s t ∧ run x t (s-1)=(!right) ∧ run x t s=right

theorem exclusive {x : Row} {s : Int} (a : Winner x s false) (b : Winner x s true) : False := by
  obtain ⟨u,f,p,k⟩ := a
  obtain ⟨v,g,_,z⟩ := b
  by_cases h : u<v
  · exact Bool.false_ne_true (((g u h).1).symm.trans p)
  by_cases l : v<u
  · exact Bool.false_ne_true (((f v l).2).symm.trans z)
  have e : u=v := by omega
  subst v
  exact Bool.false_ne_true (k.symm.trans z)

theorem arm {x : Row} {s : Int} {a u : Nat} {b : Bool}
    (h : Dark x s u) (l : a≤u) (p : run x u (s-1)=(!b)) (z : run x u s=b) :
    Winner (run x a) s b := by
  refine ⟨u-a,fun t e => ?_,?_,?_⟩
  · rw [←run_add];exact h _ (by omega)
  · rw [←run_add,Nat.add_sub_of_le l];exact p
  rw [←run_add,Nat.add_sub_of_le l];exact z

variable (q : Panel)

theorem right {x : Row} {d a l : Nat} (h : q.clear l x=true)
    (e : 2*d+3<q.distance l) (z : a≤d) :
    Winner (run x a) (q.source-↑d) true := by
  obtain ⟨p,g⟩ := Copper.corridor q _ _ h
  have u := Coupler.Surge.front p g d (by omega)
  have v := Coupler.Surge.front p g (d+1) (by omega)
  rw [show q.source-↑(d+1:Nat)=q.source-↑d-1 by omega] at v
  exact arm (fun t b => ⟨v.1 t (by omega),u.1 t b⟩) z
    (v.1 d (Nat.lt_succ_self _)) u.2.1

theorem left_win {x : Row} {d a l : Nat} (h : q.touch x l)
    (near : a+d<q.distance l) (far : q.distance l≤2*d) :
    Winner (run x a) (q.source-↑d) false := by
  let t := q.distance l-d-1
  have lo : a≤t := by unfold t;omega
  have g := (q.geometry l).2.1
  have b := ((q.blank ..).mp h.1).2
  have r (u : Nat) (e : u≤t) : run x u (q.source-↑d)=false := by
    apply CopperGuard.blankCone
    intro i p v
    exact b _ (by unfold t at e;omega) (by unfold t at e;omega)
  have z : Dark x (q.source-↑d) t := by
    intro i e
    refine ⟨CopperGuard.blankCone ?_,r i (Nat.le_of_lt e)⟩
    intro j p v
    exact b _ (by unfold t at e;omega) (by unfold t at e;omega)
  refine arm z lo ?_ (r _ (Nat.le_refl _))
  cases e : run x t (q.source-↑d-1)
  · have f : Dark x (q.source-↑d) (t+1) := by
      intro i y
      by_cases w : i<t
      · exact z i w
      rw [show i=t by omega];exact ⟨e,r t (Nat.le_refl _)⟩
    exact False.elim (Bool.false_ne_true ((cover f (q.tap l) (by unfold t;omega)
      (by unfold t;omega)).symm.trans h.2))
  rfl

theorem verdict (j r k d a : Nat) (w : Word) (first : a≤d)
    (near : a+d<q.distance (j+1)) (far : q.distance (j+2)≤2*d)
    (reach : 2*d+3<q.distance (j+3+r)) :
    Winner (run (send q j r k (q.deck j w)) a) (q.source-↑d) w.isEmpty := by
  have g : q.distance (j+1)+1≤q.distance (j+2) := Coupler.Surge.length q (j+1) 1
  cases w with
  | nil => exact right q (clear q j r k) reach first
  | cons b v =>
    cases b
    · exact left_win q (low q j r k v) (by omega) far
    exact left_win q (high q j r k v) near (by omega)

theorem winner_view (x : Row) (T a : Nat) (s : Int) (b : Bool) :
    Winner (run (view x T) a) s b ↔ Winner (run x a) (s+↑T) b := by
  simp only [Winner,Dark,←run_add,view_run,show s-1+↑T=s+↑T-1 by omega]

theorem race {j t : Nat} {x : Row} {w : Word} (h : Ruler.frame x t=q.deck j w)
    (r k d a : Nat) (first : a≤d) (near : a+d<q.distance (j+1))
    (far : q.distance (j+2)≤2*d) (reach : 2*d+3<q.distance (j+3+r)) :
    let T := origin q j r k t
    Winner (run x (T+a)) (q.source-↑d+↑T) w.isEmpty := by
  intro T
  rw [run_add,←winner_view]
  have y : view (run x T) T=send q j r k (q.deck j w) := fired h r k
  rw [y]
  exact verdict q j r k d a w first near far reach

theorem veto_race {j t : Nat} {x : Row} (h : Ruler.frame x t=q.deck j [])
    (r k l d a : Nat) (z : l≤k) (near : a+d<q.distance (j+2)) (far : q.distance (j+2)≤2*d) :
    let T := origin q j r k t
    Winner (run (changed q x j t l T) a) (q.source-↑d+↑T) false := by
  intro T
  rw [←winner_view]
  exact left_win q (obstacle h l r k z) near far

end Rule30.DoubleRelay.Bobbin.Track.Retry.West
