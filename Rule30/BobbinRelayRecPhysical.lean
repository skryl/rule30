import Rule30.BobbinRelayRecTime

/-!
Absolute coordinates for the causal tests. Each copy starts from the
ordinary physical row at its specified tick. Only the generated
contact is assigned a new value.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rec
open RingScan
set_option Elab.async false

def trial (x : Row) (t : Nat) (p : Int) (v : Bool) : Row :=
  fun i => if i=p then v else run x t i

theorem coordinate (x : Tape) (j t : Nat) (v : Bool) (i : Int) :
    row (edited x j t v) i=trial (row x) t (↑t-↑j) v (i+↑t) := by
  rw [trial,←saved]
  by_cases hit : i+↑t=↑t-↑j
  · rw [if_pos hit,row,if_neg (by omega),edited,replace,if_pos (by omega)]
  rw [if_neg hit,row,row]
  split
  · rfl
  rw [edited,replace,if_neg (by omega)]

theorem translated (x : Tape) (j t : Nat) (v : Bool) (u : Nat) (i : Int) :
    run (row (edited x j t v)) u i =
      run (trial (row x) t (↑t-↑j) v) u (i+↑t) := by
  induction u generalizing i with
  | zero => exact coordinate _ _ _ _ _
  | succ u ih =>
    rw [run,run,step,step,ih,ih,ih,
      show i-1+↑t=i+↑t-1 by omega,show i+1+↑t=i+↑t+1 by omega]

theorem placed (x : Tape) (j t : Nat) (v : Bool) (s i : Nat) (le : t≤s) :
    atTime (edited x j t v) (s-t) i=
      run (trial (row x) t (↑t-↑j) v) (s-t) (↑s-↑i) := by
  rw [atTime,Cascade.frame,translated]
  congr 1
  omega

theorem only (a b : Bool) (f : Program) (j : Nat) (v : Bool) (i : Int) :
    trial (signal a b f) (time f j) (location f j) v i ≠ run (signal a b f) (time f j) i ↔
      i=location f j ∧ v≠runBit a b f (j+1) := by
  by_cases h : i=location f j
  · subst i;simp [trial,raw]
  simp [trial,h]

theorem controls (a b : Bool) (f : Program) (j : Nat) (v : Bool) :
    run (trial (signal a b f) (time f j) (location f j) v)
      (time f (j+1)-time f j) (location f (j+1))=compute (f (j+1)) v :=
  (placed _ _ _ _ _ _ (Nat.le_of_lt (order f j))).symm.trans
    (intervenes a b f j v)

theorem through (a b : Bool) (f : Program) (j k : Nat) (v : Bool)
    (d e : Nat) (room : site f (j+1+k)<d) (de : d<e) :
    let t := date d (j+1)
    let u := date e (j+1+(k+1))
    t<u ∧
    run (trial (signal a b f) t (↑t-↑(site f j)) v) (u-t)
      (↑u-↑(site f (j+1+k)))=update f (j+1) v (k+1) := by
  have h := inRange f (j+1+k)
  have lt := (elapsed dark d e (j+1) (k+1) _ (by omega) de room).1
  exact ⟨lt,(placed _ _ _ _ _ _ (Nat.le_of_lt lt)).symm.trans
    (reaches a b f j k v d e room de)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rec
