import Rule30.CopperGuardPost

/-! A finite Courier tape must differ from the endless one within
a bounded distance immediately west of their common section. -/
namespace Rule30.Copper.GuardPost
open TrackChime.Courier
open HiddenTile.Fir (view)
open HiddenTile.Birch (Exterior)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 830000


def train (k : Nat) := prepare 0 k Sink.west

theorem matchControl (k : Nat) (j : Int) (l : j<0) (u : -64361*↑k≤j) :
    train k j=control 0 j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    change load 0 (train k) j=control 0 j
    rw [installed 0 j l]
    apply cut 0 l
    intro i p q
    exact ih i q (by unfold period at p;omega)

theorem displaced (k : Nat) :
    ¬∀j : Int,-64361*↑k-37713≤j → j<0 → train k j=control 0 j := by
  intro h
  apply distinct
  intro j l u
  have p : Port (sample (train k) false) (prepare 0 k Sink.west) false := startup ..
  have r : Port (sample (control 0) false) (control 0) false := startup ..
  have ep := (ship p).1 j u
  have er := (travel r k).1 j u
  rw [←ep,←er,trip,trip,view,view]
  apply light_cone
  intro i w _
  rw [sample,sample,initial,initial]
  by_cases g : i<0
  · rw [if_pos g,if_pos g,h _ (by unfold period at w;omega) g]
  rw [if_neg g,if_neg g]

/-- The western part of one launch. No assumption on the packet is needed. -/
def Support (x : Row) (t k : Nat) :=
  ∀j : Int,-64361*↑k-37713≤j → j<0 → run x t (160+↑k+j)=train k j

end Rule30.Copper.GuardPost
