import Rule30.QueueDialSealPatch
import Rule30.CouplerRankRead
import Rule30.CompassQueueFlareEdit

/-! A diagnostic after launch. If a site lies in the low digits of a later authenticated visit, a change there removes every parse at the old address. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Seal
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base same)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move elapsed)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
set_option maxRecDepth 4096


private theorem strict (c : Clock) (j : Nat) : c.tap j+↑j<c.d := by
  induction j with
  | zero =>
    have p : c.tap 0<c.d := by
      apply Int.lt_of_not_ge
      intro g
      exact (c.change 0).1 (c.fixed _ _ g)
    omega
  | succ j ih => have := c.decrease j;omega

private theorem reject {c : Clock} {t k m : Nat} {x : Row} {r : Int} {u : Word}
    (q : c.E+t=age k u) (e : Rightmost x (c.row t) r) (b : r≤c.d) (f : c.d≤r+↑k)
    (v : Word) : ¬parse c m x k v=true := by
  intro g
  have a := (Coupler.Rank.shared q e g b
    (by unfold Binary.bits;omega : k+1≤Binary.bits c m k v)).mp (by rw [Binary.digit,Binary.digit])
  have := strict c (k+1)
  omega

namespace Layout
variable (q : Layout)
def edited (s : Nat) (z : Int) := Flare.Copy.flip (run q.board s) z
def sample (s : Nat) (z : Int) (k : Nat) : Row :=
  fun i => run (q.edited s z) (q.visit k-s) (i+↑(q.visit k))

theorem changed (s : Nat) (z : Int) (k : Nat) (t : s≤q.visit k) :
    Rightmost (q.sample s z k) (frame q.board (q.visit k)) (z-↑s) := by
  have d : Rightmost (q.edited s z) (run q.board s) z := by
    refine ⟨by simp [edited,Flare.Copy.flip],?_⟩
    intro i h
    rw [edited,Flare.Copy.flip,if_neg (by omega)]
  have e := d.after (q.visit k-s)
  rw [←run_add,Nat.add_sub_of_le t] at e
  constructor
  · rw [sample,frame,show z-↑s+↑(q.visit k)=z+↑(q.visit k-s:Nat) by omega]
    exact e.1
  intro i h
  exact e.2 _ (by omega)

theorem displaced (s : Nat) (z : Int) (k : Nat) (l : live q.p q.w k)
    (t : s≤q.visit k) (b : z-↑s≤q.origin) (f : q.origin≤z-↑s+↑k) (m : Nat) (v : Word) :
    ¬parse q.runner m (q.sample s z k) k v=true :=
  reject (Binary.reaches (c:=q.runner) rfl l).2.1 (q.changed s z k t) b f v

theorem afterStage (t : Nat) (z : Int) (k : Nat) (l : live q.p q.w k)
    (a : q.delay+t≤q.visit k) (b : z-↑t≤q.d) (f : q.d≤z-↑t+↑k) (m : Nat) (v : Word) :
    ¬parse q.runner m (q.sample (q.delay+t) z k) k v=true :=
  q.displaced _ _ _ l a (by unfold origin;omega) (by unfold origin;omega) m v

end Layout

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Seal
