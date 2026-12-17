import Rule30.HiddenBeaconEffect

/-!
Each of the three silent input trajectories can be sampled after any
number of 17-tick cycles. The diagnostic trigger reads the stored
choice without a change to the detector or a new installation.
-/
namespace Rule30.HiddenBeacon
open HiddenTile
open Ruler (frame)

theorem returns (flag : Bool) (s : Int) (f : Int → Bool) (q n : Nat) :
    run (store flag s f q) (17*n) = store flag (s+↑(17*n)) f q := by
  funext i
  have u := congrFun (keeps flag s f q (17*n)) (i-↑(17*n))
  rw [frame,Int.sub_add_cancel] at u
  rw [u,store,store,show i-↑(17*n)-s=i-(s+↑(17*n)) by omega]
  exact reduce flag _ (by omega) _

theorem waits (s : Int) (a b : Bool) (h : (a && b)=false) (n : Nat) :
    run (gate s a b) (17*n) = gate (s+↑(17*n)) a b := by
  cases b with
  | false => rw [oneStore,returns,oneStore]
  | true =>
    have : a=false := by simpa using h
    subst a
    simp only [gate,Bool.false_eq_true,if_false]
    rw [returns,show s+10+↑(17*n)=s+↑(17*n)+10 by omega]

theorem switch (s : Int) (a b : Bool) :
    flip s (gate s a b) = gate s (!a) b := by
  funext i
  cases a <;> simp [flip,gate]

/-- After any number of silent cycles, a change at one site is
detectable exactly when the other input has been stored. -/
theorem later {s : Int} (pos : 53≤s) (b : Bool) (n : Nat) :
    (∀ t, ¬Alarm (run (gate s false b) t)) ∧
    let r := s+↑(17*n)
    let y := flip r (run (gate s false b) (17*n))
    (∃ u, Alarm (run y u)) ↔ b=true := by
  refine ⟨cold s (by simp),?_⟩
  dsimp only
  rw [waits _ _ _ (by simp),switch,detects (by omega)]
  simp

end Rule30.HiddenBeacon
