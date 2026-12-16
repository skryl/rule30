import Rule30.DoubleRelayBobbinTrackRetryColumnListen

/-! The appointments are on one laboratory site, including after
a causal intervention in the actual western signal. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue (Panel)
set_option Elab.async false

variable (q : Panel)

theorem listen_view (d j : Nat) (x : Row) (T a : Nat) (c : Int) (b : Option Bool) :
    Listen q d j (run (view x T) a) c b ↔ Listen q d j (run x a) (c+↑T) b := by
  simp only [Listen,First,decode,compareAt,←run_add,view_run]

theorem trial {j t : Nat} {x : Row} {w : Word} (h : Ruler.frame x t=q.deck j w)
    (r k d a : Nat) (l : a≤d) (v : d≤reach q (j+1)) :
    let T := origin q j r k t
    Listen q d j (run x (T+a)) (q.source-↑d+↑T) w.head? := by
  intro T
  rw [run_add,←listen_view]
  have g : view (run x T) T=send q j r k (q.deck j w) := fired h r k
  rw [g]
  exact listen q j r k d a w l v

theorem exact_head {j t : Nat} {x : Row} {w : Word} (h : Ruler.frame x t=q.deck j w)
    (r k d a : Nat) (l : a≤d) (v : d≤reach q (j+1)) (b : Option Bool) :
    let T := origin q j r k t
    Listen q d j (run x (T+a)) (q.source-↑d+↑T) b ↔ w.head?=b := by
  intro T
  have g := trial q h r k d a l v
  exact ⟨fun y => Listen.unique q g y,fun y => y ▸ g⟩

theorem override {j t : Nat} {x : Row} (h : Ruler.frame x t=q.deck j [])
    (r k e d a : Nat) (l : a≤d) (v : d≤reach q (j+1)) (z : e≤k) :
    let T := origin q j r k t
    Listen q d j (run (changed q x j t e T) a) (q.source-↑d+↑T) (some false) := by
  intro T
  rw [←listen_view]
  have b := altered q h r k e z
  have c : q.clear (j+1) (view (changed q x j t e T) T)=true := by
    rw [Queue.Panel.clear,q.band]
    exact fun i g _ => b.2 i (Int.lt_trans (q.decreasing (by omega)) g)
  exact ⟨_,armed q c l v,difference q l v b⟩

theorem override_rejects {j t : Nat} {x : Row} (h : Ruler.frame x t=q.deck j [])
    (r k e d a : Nat) (l : a≤d) (v : d≤reach q (j+1)) (z : e≤k) :
    let T := origin q j r k t
    ¬ Listen q d j (run (changed q x j t e T) a) (q.source-↑d+↑T) none := by
  intro T g
  have := Listen.unique q (override q h r k e d a l v z) g
  contradiction

theorem arm_room (n : Nat) : n≤reach q (3*n+1) := by
  have := distance q (3*n+1)
  unfold reach
  omega

theorem post (j : Nat) :
    let d := reach q (j+1)
    (lag q d (j+1)=1 ∨ lag q d (j+1)=2) ∧
      lag q d (j+2)=lag q d (j+1)+(q.distance (j+2)-q.distance (j+1)) := by
  simp only [lag,reach]
  have := distance q (j+1)
  have : q.distance (j+1)+1≤q.distance (j+2) := Coupler.Surge.length q (j+1) 1
  omega

end Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
