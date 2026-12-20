import Rule30.BobbinRelayBankFourBus

/-!
Each new arrival is followed by an ordered replay of the whole growing
word at one raw tap. Every older address receives that same stream in
parallel after its own initial arrival.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.Bus
open Pulse
set_option Elab.async false

def Prefix (w : Word) (x : Row) (n : Nat) := ∀ j, j < port (n+1) → x j=base w n j

theorem Prefix.shrink {w : Word} {x : Row} {m n : Nat} (h : Prefix w x n) (le : m ≤ n) :
    Prefix w x m := by
  intro j hj
  have late := mono (show m+1 ≤ n+1 by omega)
  rw [h _ (by omega)]
  exact Deck.same _ (show m+1 ≤ n+1 by omega) j (by rwa [fixed])

theorem finitePrefix (w : Word) {n N : Nat} (len : n < N) : Prefix w (program w N) n :=
  fun _ l => Deck.same _ len _ (by rw [fixed]; exact l)

theorem infinitePrefix (w : Word) (n : Nat) : Prefix w (feed w) n :=
  fun _ l => Deck.take _ _ _ (by rw [fixed]; exact l)

theorem Prefix.local {w : Word} {x : Row} {n t : Nat} (h : Prefix w x n)
    {j : Int} (rt : j ≤ port n+42) (early : t ≤ 2*span n) :
    cell x t j=cell (base w n) t j := by
  apply light_cone
  intro k _ hi
  exact h _ (by rw [sep]; have := long n; omega)

theorem Prefix.tap {w : Word} {x : Row} {n : Nat} (h : Prefix w x n) :
    cell x (date n) 3 = w n := by
  rw [h.local (by have := bound n;omega) (by unfold date;omega),tapBase]

theorem Prefix.pair {w : Word} {x : Row} {i n : Nat} (h : Prefix w x n)
    (pos : 0 < i) (le : i ≤ n) :
    Pair x (date n) i (w i) (w n) := by
  have rt := mono le
  have len := long n
  have e := atBase w pos le
  constructor
  · exact (h.local (by omega) (by unfold date;omega)).trans e.sent
  · exact (h.local (by omega) (by unfold date;omega)).trans e.onlyFirst
  · exact (h.local (by omega) (by unfold date;omega)).trans e.nor
  · exact (h.local (by omega) (by unfold date;omega)).trans e.parity
  · exact (h.local (by omega) (by unfold date;omega)).trans e.both
  · exact (h.local (by omega) (by unfold date;omega)).trans e.stored

/-- Uniform return of the whole active part of the word, also at
every later time through the replay. -/
theorem Prefix.repeated {w : Word} {x : Row} {n t : Nat} (h : Prefix w x n)
    {j : Int} (lo : 0 ≤ j) (rt : j ≤ port n+42) (early : t ≤ span n) :
    cell x (span n+t) j=cell x t j := by
  have blank : Blank (base w n) (↑(depth n)) := by
    intro k l
    have ln := (Deck.shape (assemble w) n).1
    unfold depth at l
    apply Deck.beyond
    change Deck.port (assemble w) n + ↑(42:Nat) ≤ k
    omega
  have p := periodic blank t 0 j (by omega)
  rw [h.local rt (by omega),h.local rt (by omega),Nat.add_comm (span n) t]
  simpa only [delay,Nat.add_zero,span] using p

theorem dates {i n : Nat} (le : i ≤ n) : date i ≤ date n := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step m l ih => exact Nat.le_trans ih (Nat.le_of_lt (later m))

def event (n i : Nat) := span n+date i

theorem ordered (n : Nat) :
    date n < event n 0 ∧ event n n+3 < date (n+1) ∧
    ∀ i, event n i < event n (i+1) := by
  have e : limit (n+1)=limit n+46+6*span n := rfl
  have b : limit (n+1)+46 < span (n+1) := Nat.lt_two_pow_self
  have l := long n
  refine ⟨?_,?_,fun i => Nat.add_lt_add_left (later i) _⟩ <;> unfold event date <;> omega

theorem Prefix.tape {w : Word} {x : Row} {n : Nat} (h : Prefix w x n)
    (i : Nat) (le : i ≤ n) :
    run x (event n i) (3+↑(event n i)) = w i := by
  have l := dates le
  exact (h.repeated (j:=3) (by decide) (by have := bound n;omega)
    (show date i ≤ span n by unfold date at *;omega)).trans (h.shrink le).tap

theorem Prefix.gates {w : Word} {x : Row} {i j n : Nat} (h : Prefix w x n)
    (pos : 0 < i) (le : i ≤ j) (lt : j ≤ n) :
    Pair x (event n j) i (w i) (w j) := by
  have rt := mono (Nat.le_trans le lt)
  have lo := bound i
  have len := long n
  have early := dates lt
  have e := (h.shrink lt).pair pos le
  unfold event
  constructor
  · exact (h.repeated (by omega) (by omega) (by unfold date at *;omega)).trans e.sent
  · exact (h.repeated (by omega) (by omega) (by unfold date at *;omega)).trans e.onlyFirst
  · exact (h.repeated (by omega) (by omega) (by unfold date at *;omega)).trans e.nor
  · exact (h.repeated (by omega) (by omega) (by unfold date at *;omega)).trans e.parity
  · exact (h.repeated (by omega) (by omega) (by unfold date at *;omega)).trans e.both
  · rw [Nat.add_assoc]
    exact (h.repeated (by omega) (by omega) (by unfold date at *;omega)).trans e.stored

/-- One orbit, one fixed ray, no decoder. The dates are external. -/
theorem tape (w : Word) (n i : Nat) (le : i ≤ n) :
    run (feed w) (event n i) (3+↑(event n i)) = w i :=
  (infinitePrefix w n).tape i le

end Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.Bus
