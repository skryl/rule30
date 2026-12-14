import Rule30.TransitParity
import Rule30.TransitColumns

/-!
A family of odd returns may use different times, exterior bits, and
register orders. It is enough that sufficiently many different
initial words of some common width occur. No period requirement on
the full finite-support configuration is imposed.
-/
namespace Rule30.Transit.Capacity
open Arithmetic Cuts

def Returns (n : Nat) (a : Tape) : Prop :=
  ∃ x t, Matches n a x.val ∧ Matches n a (steps x (2*t+1)).val

def ManyOdd : Prop :=
  ∀ m, ∃ n w, (∀ t, Returns n (w t)) ∧ Exceeds w n 0 (cap m n)

private theorem at_width {w : Nat → Tape} {m n : Nat}
    (p : Exceeds w n 0 (cap m n)) (pos : 0 < m) :
    ∃ s, s+m ≤ n ∧ ∀ a, ∃ t, Matches m a (atOffset w t s) := by
  let u (t : Nat) : Tape := fun i => if i < n then w t i else false
  have q : Exceeds u n 0 (cap m n) := by
    obtain ⟨f,h⟩ := p
    refine ⟨f,fun i j lt le e => h i j lt le (fun z hz => ?_)⟩
    simpa only [atOffset,u,Nat.zero_add,if_pos hz] using e z hz
  obtain ⟨s,b⟩ := covers q
  have le : s+m ≤ n := by
    obtain ⟨t,h⟩ := b (fun _ => true)
    have v := h (m-1) (by omega)
    change true = if s+(m-1) < n then _ else false at v
    split at v
    · omega
    · contradiction
  refine ⟨s,le,fun a => ?_⟩
  obtain ⟨t,h⟩ := b a
  refine ⟨t,fun i hi => ?_⟩
  simpa only [atOffset,u,if_pos (show s+i < n by omega)] using h i hi

theorem many_odd (p : ManyOdd) : OddReturn := by
  intro m x
  by_cases z : m = 0
  · exact ⟨x,0,Near.refl _ _,fun _ hi => by omega⟩
  obtain ⟨n,w,r,u⟩ := p m
  obtain ⟨s,le,b⟩ := at_width u (by omega)
  obtain ⟨t,d⟩ := b x.val
  obtain ⟨y,q,h,g⟩ := r t
  refine ⟨drop s y,q,fun i hi => (d _ hi).trans (h (s+i) (by omega)),?_⟩
  rw [← drop_steps]
  exact fun i hi => (d _ hi).trans (g (s+i) (by omega))

theorem many_odd_iff : ManyOdd ↔ OddReturn := by
  refine ⟨many_odd,fun h m => ⟨m,Nat.testBit,fun t => ?_,fun i => i,?_⟩⟩
  · obtain ⟨x,k,a,b⟩ := h m (cut t.testBit m)
    refine ⟨x,k,fun i hi => ?_,fun i hi => ?_⟩
    · simpa only [cut,if_pos hi] using a i hi
    · simpa only [cut,if_pos hi] using b i hi
  · intro i j lt le eq
    apply Nat.ne_of_lt lt
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases v : r < m
    · simpa only [atOffset,Nat.zero_add] using eq r v
    have l : j < 2^m := by rw [← first_loss];omega
    have u := Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt v))
    rw [Nat.testBit_lt_two_pow u,Nat.testBit_lt_two_pow (Nat.lt_trans lt u)]

theorem many_odd_physical : ManyOdd ↔ Physical := many_odd_iff.trans odd_physical

/-- An odd-time strided return of only the indicated word length
suffices. The register need not return in full. -/
def OddWave (n : Nat) (v : Tape) : Prop :=
  ∃ k t, Wave v k ∧ Matches n v (rows v k (2*t+1))

theorem OddWave.returns {n : Nat} {v : Tape} (p : OddWave n v) : Returns n v := by
  obtain ⟨k,t,w,a⟩ := p
  let N := n+2*(2*t+1)
  refine ⟨cut v N,t,fun i hi => ?_,fun i hi => ?_⟩
  · change v i = if i < N then v i else false
    rw [if_pos (by unfold N;omega)]
  · rw [w.inside N _ i (by unfold N;omega)]
    exact a i hi

theorem returns_wave {n : Nat} {a : Tape} (p : Returns n a) :
    ∃ v, Matches n a v ∧ OddWave n v := by
  obtain ⟨x,t,g,h⟩ := p
  let k := n+2*(2*t+1)+3
  have hk : 2 < k := by unfold k;omega
  let v := fill k hk x.val
  have w : Wave v k := fill_wave _ _ _
  have initial : Matches n a v := fun i hi =>
    (g i hi).trans (fill_initial k hk _ _ (by unfold k;omega)).symm
  have eq : Near k x (cut v k) := by
    intro i hi
    simp only [cut,v,if_pos hi,fill_initial k hk x.val i hi]
  have b : Near n (steps x (2*t+1)) (steps (cut v k) (2*t+1)) :=
    Near.steps (Near.mono eq (by unfold k;omega))
  refine ⟨v,initial,k,t,w,fun i hi => ?_⟩
  unfold rows
  rw [← w.inside k _ i (by unfold k;omega),← b i hi,← h i hi,initial i hi]

def ManyOddWaves : Prop :=
  ∀ m, ∃ n w, (∀ t, OddWave n (w t)) ∧ Exceeds w n 0 (cap m n)

theorem waves_iff : ManyOddWaves ↔ ManyOdd := by
  constructor
  · intro h m
    obtain ⟨n,w,u,p⟩ := h m
    exact ⟨n,w,fun t => (u t).returns,p⟩
  · intro h m
    obtain ⟨n,w,u,f,p⟩ := h m
    let v (t : Nat) := Classical.choose (returns_wave (u t))
    have q (t : Nat) : Matches n (w t) (v t) ∧ OddWave n (v t) :=
      Classical.choose_spec (returns_wave (u t))
    refine ⟨n,v,fun t => (q t).2,f,fun i j lt le eq => p i j lt le (fun r hr => ?_)⟩
    simp only [atOffset,Nat.zero_add]
    rw [(q _).1 _ hr,(q (f j)).1 _ hr]
    simpa only [atOffset,Nat.zero_add] using eq r hr

theorem odd_waves_physical : ManyOddWaves ↔ Physical := waves_iff.trans many_odd_physical

/-- A sufficient condition using only registers with full odd
strided returns and no lower bound on any one orbit length. -/
def OddSeeds : Prop :=
  ∀ m, ∃ n w, (∀ t, Wave (w t) n ∧ ∃ p, Matches n (w t) (rows (w t) n (2*p+1))) ∧
    Exceeds w n 0 (cap m n)

theorem odd_seeds_physical (h : OddSeeds) : Physical := by
  apply odd_waves_physical.mp
  intro m
  obtain ⟨n,w,p,e⟩ := h m
  refine ⟨n,w,fun t => ?_,e⟩
  obtain ⟨q,u⟩ := (p t).2
  exact ⟨n,q,(p t).1,u⟩

end Rule30.Transit.Capacity
