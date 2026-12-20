import Rule30.BobbinRelayBankFourArm

/-!
A single live bit addresses an arbitrary subset of the old bank. Both
the original row and the diagnostic copy already contain all later
commands. The change happens in flight after the old registers have
been written and before the next bank observation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.Mask
open Pulse
set_option Elab.async false

def Prefix (w : Tape) (x : Row) (k : Nat) :=
  ∀ j, j < port (k+1) → x j=prefixRow w k j

theorem finitePrefix (w : Tape) {k N : Nat} (lt : k < N) :
    Prefix w (Deck.program (assemble w) N) k := by
  intro j hj
  exact Deck.same _ lt j (by rw [fixed]; exact hj)

theorem infinitePrefix (w : Tape) (k : Nat) :
    Prefix w (Deck.feed (assemble w)) k := by
  intro j hj
  exact Deck.take _ _ j (by rw [fixed]; exact hj)

def redirect (x : Row) (k : Nat) : Row := fun j =>
  if j=pin k+arm k then !run x (arm k) j else run x (arm k) j

theorem actual {w : Tape} {x : Row} {k : Nat} (h : Prefix w x k) :
    run x (arm k) (pin k+arm k) = !(w k).1 := by
  rw [← armed w k]
  have d := (ports k).2.2
  have diff : date k = half k*2-4 := by
    unfold date span depth half
    rw [← Nat.pow_succ]
  have b : limit k+45 < half k := Nat.lt_two_pow_self
  exact light_cone (fun j _ hi => h j (by unfold pin arm at hi; omega))

theorem changed {w : Tape} {x : Row} {k i : Nat} (h : Prefix w x k) (le : i ≤ k) :
    run (redirect x k) (date k - arm k) (port i+date k) = value (change w k) i k := by
  have obs : signal (prefixRow (change w k) k) i k = value (change w k) i k :=
    finite _ le (Nat.lt_succ_self k)
  refine Eq.trans ?_ obs
  unfold signal cell
  have source : run (prefixRow (change w k) k) (date k) =
      run (run (prefixRow (change w k) k) (arm k)) (date k-arm k) := by
    rw [← run_add,Nat.add_sub_of_le (Nat.le_of_lt (inside k))]
  refine Eq.trans ?_ (congrFun source _).symm
  have before : port i ≤ port k := Deck.mono (assemble (fun _ => idOp)) le
  have bound := (ports k).2.2
  have low := (ports i).1
  have gap := inside k
  apply light_cone
  intro j lo hi
  let r := j-arm k
  have init : cell x (arm k) r = cell (prefixRow w k) (arm k) r := by
    apply light_cone
    intro v _ hv
    exact h v (by unfold r at hv; omega)
  have alt := generated w k r (by unfold r; omega)
  unfold cell at init alt
  rw [show r+arm k=j by unfold r; omega] at init alt
  rw [redirect,init,alt]
  simp only [show (r=pin k) = (j=pin k+arm k) by apply propext;unfold r;omega]

theorem priorCarry (w : Tape) (k i d : Nat) (h : i+d ≤ k) :
    carrier (change w k) i d = carrier w i d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [carrier,carrier,ih (i+1) (by omega)]
    simp only [change,if_neg (show i ≠ k by omega)]

theorem prior (w : Tape) (k i n : Nat) (le : i ≤ n) (lt : n < k) :
    value (change w k) i n=value w i n := by
  rw [value,value,priorCarry w k _ _ (by omega)]
  simp only [change,if_neg (show i≠k by omega)]

theorem reversed (w : Tape) {i k : Nat} (lt : i < k) :
    value (change w k) i k = (value w i k ^^ (w i).2.2) := by
  cases k with
  | zero => omega
  | succ k =>
    have le : i ≤ k := by omega
    rw [transition _ le,transition w le,prior w _ _ _ le (by omega)]
    simp [change,show i ≠ k+1 by omega]
    generalize value w i k=a
    generalize (w i).2.2=b
    generalize (w (k+1)).1=c
    cases a <;> cases b <;> cases c <;> rfl

theorem exactSubset {w : Tape} {x : Row} {k : Nat} (h : Prefix w x k) :
    run x (arm k) (pin k+arm k) = !(w k).1 ∧
    (∀ i < k,
      run (redirect x k) (date k-arm k) (port i+date k) =
        (signal x i k ^^ (w i).2.2)) ∧
    run (redirect x k) (date k-arm k) (port k+date k) = signal x k k := by
  have measured {i : Nat} (le : i ≤ k) : signal x i k=value w i k := by
    apply readout _ _ le
    rw [Deck.read,Deck.capture _ x le,unpack]
    intro j hj
    rw [fixed] at hj
    exact h _ hj
  refine ⟨actual h,fun i hi => ?_,?_⟩
  · rw [changed h (Nat.le_of_lt hi),measured (Nat.le_of_lt hi),reversed _ hi]
  rw [changed h (Nat.le_refl _),measured (Nat.le_refl _),first,first]
  simp [change]

end Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.Mask
