import Rule30.TwoFiveRateBoard

/-!
The two possible responses at the first Y test produce the same
residual Y and the same X. After i X debits their Y values differ
by i. Later, x successive raw Y tests distinguish the responses.
-/
namespace Rule30.Two.Feedback.Five.Rate

variable {v : Row} {w : Stock} {b p : Bool} {k n m e : Nat}

theorem Forward.pass (a : Forward v k w n b) (i : Nat) (c : i≤n) :
    Forward (run v (52*i)) k w (n-i) b := by
  induction i generalizing n v with
  | zero => exact a
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [show 52*(i+1)=52+52*i by omega,run_add,Nat.succ_sub_succ]
      exact ih a.next (by omega)

theorem Back.common (a : Back v k w m e b p) :
    ∃ q, Back (run v (52*m)) k w 0 e b q := by
  induction m generalizing p v with
  | zero => exact ⟨_,a⟩
  | succ m ih =>
    obtain ⟨f,g,u⟩ := a
    rw [ret,copies] at u
    have t := u.step
    rw [(cause b p).2.2.1] at t
    rw [show 52*(m+1)=52+52*m by omega,run_add]
    exact ih (p:=(!p)) ⟨by omega,g,t⟩

theorem Back.optional (a : Back v k w 0 e b p) (i : Nat) (c : i≤e) :
    ∃ q, Back (run v (52*i)) k w 0 (e-i) b q := by
  induction i generalizing p v e with
  | zero => exact ⟨_,a⟩
  | succ i ih =>
    cases e with
    | zero => omega
    | succ e =>
      obtain ⟨f,g,u⟩ := a
      rw [ret,copies,copies] at u
      have t := u.step
      rw [(cause b p).2.2.2.1] at t
      rw [show 52*(i+1)=52+52*i by omega,run_add,Nat.succ_sub_succ]
      exact ih (p:=p ^^ b) ⟨f,by omega,t⟩ (by omega)

def current (w : Stock) (n : Nat) (b : Bool) := w.total b-weight b n

theorem grow (x y i : Nat) (c : i≤x) (edit : Bool) :
    Forward (run (entry x y edit) (52*i)) (delay x y) (inventory x (y-1))
      (x-i) (rate y edit) ∧
    current (inventory x (y-1)) (x-i) (rate y edit)=y-1+weight (rate y edit) i := by
  refine ⟨(opening x y edit).2.1.pass i c,?_⟩
  rw [current,total]
  generalize rate y edit=g
  cases g <;> simp [weight,amount] <;> omega

theorem apart (x y i : Nat) (h : i≤x) :
    let r := current (inventory x (y-1)) (x-i)
    r (rate y true)=r (rate y false)+i ∨ r (rate y false)=r (rate y true)+i := by
  dsimp only
  rw [(grow x y i h true).2,(grow x y i h false).2]
  cases y <;> simp [rate,weight,amount] <;> omega

theorem returning (x y : Nat) (edit : Bool) :
    Back (run (entry x y edit) (52*(x+1))) (delay x y) (inventory x (y-1))
      (x+(y-1)) x (rate y edit) false := by
  have p := (grow x y x (Nat.le_refl x) edit).1
  rw [Nat.sub_self] at p
  rw [Nat.mul_succ,run_add]
  exact p.cross

def clock (x y i : Nat) := 30+52*(x+1+(x+(y-1))+i)
def spot (x y i : Nat) := origin (ret (inventory x (y-1)) 0 (x-i)) (delay x y)-1

theorem optional (x y i : Nat) (c : i≤x) (edit : Bool) :
    ∃ q, Back (run (cut x y edit) (clock x y i)) (delay x y) (inventory x (y-1))
      0 (x-i) (rate y edit) q := by
  obtain ⟨_,a⟩ := (returning x y edit).common
  rw [clock,show 30+52*(x+1+(x+(y-1))+i)=30+52*(x+1)+52*(x+(y-1))+52*i by omega,
    run_add,run_add,run_add]
  exact a.optional i c

theorem literal (x y i : Nat) (c : i≤x) (edit : Bool) :
    run (cut x y edit) (clock x y i+5) (spot x y i) =
      (decide (i=x) || !rate y edit) := by
  obtain ⟨_,a⟩ := optional x y i c edit
  rw [run_add,spot,a.read.2.2]
  generalize rate y edit=g
  cases g <;> simp [amount] <;> omega

/-- All x disjoint later tests read opposite bits. Both turn high
at the final delimiter. The edit orbit starts at physical tick 9. -/
theorem disagree (x y i : Nat) (l : i≤x) :
    run (cut x y true) (clock x y i+5) (spot x y i) ≠
      run (fixed x y) (9+(clock x y i+5)) (spot x y i) ↔ i<x := by
  rw [run_add _ 9]
  change _ ≠ run (cut x y false) _ _ ↔ _
  rw [literal _ _ _ l,literal _ _ _ l]
  cases y <;> simp [rate] <;> omega

end Rule30.Two.Feedback.Five.Rate
