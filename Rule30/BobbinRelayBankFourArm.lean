import Rule30.BobbinRelayBankFourMask

/-!
The actual trigger can be redirected after previous writes. A partial
clock return makes the two candidate prefixes agree at all but one
site. The fixed neighboring bits ensure the complemented trigger is
still the only difference one tick later.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.Mask
open Pulse
set_option Elab.async false

def change (w : Tape) (k : Nat) : Tape := fun i =>
  if i=k then (!(w i).1,(w i).2) else w i

def prefixRow (w : Tape) (k : Nat) := Deck.program (assemble w) (k+1)
def pin (k : Nat) := port k+9

theorem priorRows (w : Tape) (k n : Nat) (le : n ≤ k) :
    Deck.program (assemble (change w k)) n = Deck.program (assemble w) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have same : assemble (change w k) n=assemble w n := by
      simp only [assemble,change,if_neg (show n ≠ k by omega)]
    simp only [Deck.program,fixed,same,ih (by omega)]

theorem ports (k : Nat) : 3 ≤ port k ∧ port k + 26 < port (k+1) ∧
    port k + 2*(date k : Int) < port (k+1) := by
  have a := (Deck.shape (assemble (fun _ => idOp)) k).2
  have b := Deck.sep (assemble (fun _ => idOp)) k
  unfold port
  change _ + (↑(26:Nat):Int) + 3 < _ ∧ _ at b
  omega

theorem around (w : Tape) (k : Nat) :
    prefixRow w k (pin k-1) = true ∧
    prefixRow w k (pin k) = (w k).1 ∧
    prefixRow w k (pin k+1) = true := by
  have pri (u : Fin 26) := recorded w (Nat.lt_succ_self k) u
  unfold prefixRow pin
  rw [show port k+9-1=port k+↑((⟨8,by decide⟩:Fin 26).val) by simp;omega,
    show port k+9+1=port k+↑((⟨10,by decide⟩:Fin 26).val) by simp;omega]
  exact ⟨(pri ⟨8,by decide⟩).trans rfl,(pri ⟨9,by decide⟩).trans rfl,
    (pri ⟨10,by decide⟩).trans rfl⟩

theorem switched (w : Tape) (k : Nat) (j : Int) :
    prefixRow (change w k) k j =
      if j=pin k then !prefixRow w k j else prefixRow w k j := by
  by_cases e : j=pin k
  · subst j
    rw [if_pos rfl,(around _ _).2.1,(around _ _).2.1,change,if_pos rfl]
  rw [if_neg e]
  by_cases low : j < port k
  · unfold prefixRow
    simp only [Deck.program,fixed,if_neg (show ¬ port k ≤ j by omega),
      priorRows w k k (Nat.le_refl _)]
  by_cases high : port k+26 ≤ j
  · have beyond (v : Tape) : prefixRow v k j=false := by
      apply Deck.beyond
      rw [fixed]
      exact high
    rw [beyond,beyond]
  let u : Fin 26 := ⟨(j-port k).toNat,by omega⟩
  have val : j=port k+u.val := by dsimp [u]; omega
  have ne : u.val ≠ 9 := by unfold pin at e; omega
  rw [val,prefixRow,prefixRow,recorded _ (Nat.lt_succ_self k) u,
    recorded _ (Nat.lt_succ_self k) u]
  simp [literal,change,ne]

def half (k : Nat) := 2^(limit k+45)
def arm (k : Nat) := half k+1

theorem inside (k : Nat) : arm k < date k := by
  have h : limit k+45 < half k := Nat.lt_two_pow_self
  have v : span k=half k*2 := by unfold span depth half; rw [← Nat.pow_succ]
  unfold arm date
  omega

theorem after (n : Nat) : date n < arm (n+1) := by
  have h : limit (n+1) = limit n + 46 + 6*span n := rfl
  have b : limit (n+1)+45 < half (n+1) := Nat.lt_two_pow_self
  unfold arm date
  omega

theorem returns (w : Tape) (k : Nat) (j : Int) (hj : 0 ≤ j) :
    cell (prefixRow w k) (half k) j = prefixRow w k j := by
  have free : Blank (prefixRow w k) (↑(limit k+45:Nat)) := by
    intro i hi
    apply Deck.beyond
    have e := (Deck.shape (assemble w) k).1
    change Deck.port (assemble w) k + ↑(26:Nat) ≤ i
    omega
  have h := periodic free 0 0 j (by omega)
  simpa only [Nat.zero_add,start,delay,Nat.add_zero,half] using h

theorem armed (w : Tape) (k : Nat) :
    cell (prefixRow w k) (arm k) (pin k) = !(w k).1 := by
  have := (ports k).1
  have p : 0 ≤ pin k := by unfold pin; omega
  rw [arm,tick,returns w k _ p,returns w k _ (by omega),
    (around w k).2.1,(around w k).2.2]
  simp

theorem generated (w : Tape) (k : Nat) (j : Int) (lo : 0 ≤ j) :
    cell (prefixRow (change w k) k) (arm k) j =
      if j=pin k then !cell (prefixRow w k) (arm k) j else cell (prefixRow w k) (arm k) j := by
  by_cases e : j=pin k
  · subst j
    rw [if_pos rfl,armed,armed,change,if_pos rfl]
  rw [if_neg e,arm,tick,tick,returns _ _ _ lo,returns _ _ _ lo,
    returns _ _ _ (by omega),returns _ _ _ (by omega),
    returns _ _ _ (by omega),returns _ _ _ (by omega),
    switched,switched,switched,if_neg e]
  by_cases a : j+1=pin k
  · rw [if_neg (show j+2 ≠ pin k by omega),a,show j+2=pin k+1 by omega,(around w k).2.2]
    simp
  rw [if_neg a]
  by_cases b : j+2=pin k
  · rw [show j+1=pin k-1 by omega,(around w k).1];simp
  rw [if_neg b]

end Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.Mask
