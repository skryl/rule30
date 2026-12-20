import Rule30.BobbinRelayBank

/-!
The whole bank on one trajectory. Every previous register incorporates
the latest arrival unless a reset between them blocks transmission.
A reset can freeze an arbitrarily long prefix while growth continues.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank
open Pulse
set_option Elab.async false

def Crossing (x : Row) (i n : Nat) := cell x (clock n) (port i)

theorem bank (w : Tape) (n : Nat) (i d : Nat) (sum : i+d=n) :
    Carry (cell (program w (n+1)) (clock n)) (port i) (scan w i (d+1)) := by
  have inv := prior w n
  have pos (u : Nat) : 0 ≤ port u := by have := bound u; omega
  induction d generalizing i with
  | zero =>
    simp only [Nat.add_zero] at sum
    subst i
    rw [scan,scan]
    apply through inv (pos n)
    · intro k lo hi
      exact placed w (Nat.lt_succ_self _) k lo (by have := (separation n).1; omega)
    · have free := front (blankRight w n) (clock n)
      exact ⟨free _ (by omega),by rw [free _ (by omega),free _ (by omega)];rfl⟩
  | succ d ih =>
    have endpt := (separation i).1
    have inside : i < n+1 := by omega
    rw [scan]
    apply through inv (pos i)
    · intro k lo hi
      exact placed w inside k lo (by omega)
    · apply pass inv (by have := pos i; omega) endpt _ (ih _ (by omega))
      intro k l r
      rw [placed w inside _ (by omega) r,card,if_neg (by omega),if_neg (by omega),
        if_neg (by omega)]

/-- A finite program and the infinite continuation run identically up to
the indicated observation. No comparison is required during execution. -/
theorem crossing (w : Tape) (x : Row) {i n : Nat} (le : i ≤ n)
    (e : ∀ j, j < port (n+1) → x j = program w (n+1) j) :
    Crossing x i n = scan w i (n+1-i) := by
  have d := bank w n i (n-i) (by omega)
  rw [show n+1-i=n-i+1 by omega,← d.1]
  unfold Crossing cell
  apply light_cone
  intro j _ hi
  exact e j (by have := before le; have := (separation n).2; omega)

theorem finite (w : Tape) {i n N : Nat} (le : i ≤ n) (h : n < N) :
    Crossing (program w N) i n = scan w i (n+1-i) :=
  crossing w _ le (same w h)

theorem forever (w : Tape) {i n : Nat} (le : i ≤ n) :
    Crossing (feed w) i n = scan w i (n+1-i) :=
  crossing w _ le (take w _)

def Reads (w : Tape) (x : Row) (n : Nat) :=
  ∀ i, i ≤ n → Crossing x i n = scan w i (n+1-i)

theorem newest {w : Tape} {x : Row} {n : Nat} (h : Reads w x n) :
    Crossing x n n = act (w n) false := by
  rw [h _ (Nat.le_refl _),show n+1-n=1 by omega,scan,scan]

theorem neighbor {w : Tape} {x : Row} {n i : Nat} (h : Reads w x n) (lt : i < n) :
    Crossing x i n = act (w i) (Crossing x (i+1) n) := by
  rw [h _ (by omega),h _ (by omega),show n+1-i=n+1-(i+1)+1 by omega,scan]

/-- A new register always starts with the update produced by its own
opcode. Its neighbor at the preceding address controls the transfer
farther towards lower addresses. -/
theorem propagation {w : Tape} {x : Row} {n : Nat}
    (old : Reads w x n) (fresh : Reads w x (n+1)) {i : Nat} (le : i ≤ n) :
    (Crossing x i (n+1) ^^ Crossing x i n) =
      ((decide (∀ j : Fin (n+1-i), (w (i+j.val)).1 = false)) &&
        Crossing x (n+1) (n+1)) := by
  let valid (u : Nat) := ∀ j, u ≤ j → j ≤ n → (w j).1 = false
  have delta (d u : Nat) (sz : u+d = n) :
      Crossing x u (n+1) ≠ Crossing x u n ↔
        valid u ∧ Crossing x (n+1) (n+1) = true := by
    induction d generalizing u with
    | zero =>
      rw [show u=n by omega,neighbor fresh (Nat.lt_succ_self n),newest old]
      have rv : valid n ↔ (w n).1 = false :=
        ⟨fun v => v n (by omega) (by omega), fun v j hl hr => by rwa [show j=n by omega]⟩
      rw [rv,act,act]
      cases (w n).1 <;> cases (w n).2 <;> cases Crossing x (n+1) (n+1) <;> decide
    | succ d ih =>
      have rv : valid u ↔ (w u).1 = false ∧ valid (u+1) := by
        constructor
        · exact fun v => ⟨v u (by omega) (by omega),fun j lo hi => v j (by omega) hi⟩
        · rintro ⟨v,r⟩ j lo hi
          by_cases e : j=u
          · rwa [e]
          exact r j (by omega) hi
      rw [neighbor fresh (show u < n+1 by omega),neighbor old (show u < n by omega),
        rv,and_assoc,← ih (u+1) (by omega)]
      unfold act
      cases (w u).1 <;> cases (w u).2 <;>
        cases Crossing x (u+1) (n+1) <;> cases Crossing x (u+1) n <;> decide
  have vt : valid i ↔ ∀ j : Fin (n+1-i), (w (i+j.val)).1 = false := by
    constructor
    · exact fun v j => v _ (by omega) (by omega)
    intro r j lo hi
    simpa [Nat.add_sub_of_le lo] using r ⟨j-i,by omega⟩
  have eq := delta (n-i) i (by omega)
  rw [vt] at eq
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,decide_eq_true_eq,←eq]
  cases Crossing x i (n+1) <;> cases Crossing x i n <;> decide

/-- One variable command site per arrival suffices to update the entire
old bank by a new bit and to append that bit. -/
def broadcast (p : Nat → Bool) : Tape := fun i => (false,!p i)

theorem append {p : Nat → Bool} {x : Row} {n : Nat}
    (old : Reads (broadcast p) x n) (fresh : Reads (broadcast p) x (n+1)) :
    Crossing x (n+1) (n+1) = p (n+1) ∧
      ∀ i ≤ n, Crossing x i (n+1) = (Crossing x i n ^^ p (n+1)) := by
  have e : Crossing x (n+1) (n+1) = p (n+1) := by
    simpa [broadcast,act] using newest fresh
  refine ⟨e,fun i hi => ?_⟩
  have d := propagation old fresh hi
  rw [e] at d
  simp only [broadcast,implies_true,decide_true,Bool.true_and] at d
  cases a : Crossing x i (n+1) <;> cases b : Crossing x i n <;>
    cases c : p (n+1) <;> simp [a,b,c] at d ⊢

theorem infinite (p : Nat → Bool) (n : Nat) :
    let r := feed (broadcast p)
    Crossing r (n+1) (n+1) = p (n+1) ∧
      ∀ i ≤ n, Crossing r i (n+1) = (Crossing r i n ^^ p (n+1)) :=
  append (fun _ h => forever _ h) (fun _ h => forever _ h)

end Rule30.ForwardLoom.Bobbin.Relay.Bank
