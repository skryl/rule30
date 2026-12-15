import Rule30.DoubleRelayRateSelect

/-!
The ordinary program alternates pairs and triples. Independently,
arbitrary assignments to the payment selector on successive even
rounds set the amounts for every following odd round. Each selection
takes effect before the next one is possible.
-/
namespace Rule30.Two.RelayRate
open Feedback.Wall
open Choice (center)
open Choice.Index (tag)
open RelayAlt (odd odd_succ)

def order (x y w : Nat) := decide (y<x) ^^ odd (gap x y-(w+1))

theorem oriented (x y w : Nat) (g : Bool) (h : w<gap x y) :
    (result x y g ^^ odd w)=order x y w := by
  have u : x≠y := by unfold gap at h;omega
  have v : (odd (gap x y-1) ^^ odd w)=odd (gap x y-(w+1)) := by
    apply Bool.eq_iff_iff.mpr;simp [odd];omega
  rw [result,Stage.final,Stage.side,if_neg u,Stage.turns,order,← v,Bool.xor_assoc]

theorem alternates (x y w : Nat) (h : w+1<gap x y) :
    order x y w=(!order x y (w+1)) := by
  rw [order,order,show gap x y-(w+1)=gap x y-(w+1+1)+1 by omega,odd_succ]
  cases decide (y<x) <;> cases odd (gap x y-(w+1+1)) <;> rfl

theorem repeated (x y w : Nat) (g : Bool) (h : w<gap x y)
    (b : Nat) (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let k := slots x y-base (w+1)
    let t := 1040*k+4
    let c := center (base (w+1)) (padding x y)
    let z := run (install x y g) t
    current z b=some (branch (w+1) (order x y w)) ∧
    z (c+72)=order x y w ∧ z (c+74)=order x y w := by
  obtain ⟨p,q,e,_,_,_⟩ := start_facts w h
  have u := (enter p q g).branch w h (by omega) hb
  dsimp only at u ⊢
  rw [pass,e,Nat.sub_self,oriented x y w g h] at u
  rw [run_add]
  exact u

theorem marker (h p : Nat) :
    let k := root h
    Stage.mask (.send h p)=true ↔ 0<k ∧ k<root (h+p) ∧ h=base k+1 := by
  obtain ⟨lo,hi⟩ := bounds h
  have j := (bounds (h+p)).2
  have v : root h≤root (h+p) := by
    apply Decidable.byContradiction;intro c
    have := mono (show root (h+p)+1≤root h by omega);omega
  rw [successor] at hi
  dsimp only
  rw [Stage.mask,Stage.decode,Stage.locate]
  split
  · simp [Stage.turn] <;> omega
  cases e : h-base (root h) with
  | zero => simp [Stage.turn] <;> omega
  | succ i => cases i <;> simp [Stage.turn] <;> omega

def wait (q : Nat) := 1040*((target (q+1)).left-(mid q).left)

theorem span_between (q : Nat) :
    (target (q+1)).left=(mid q).left+(4*q+5) := by
  rw [target_left,height,target_left,show 2*(q+1)+1=2*q+1+1+1 by omega,
    successor (2*q+1+1),successor (2*q+1)]
  omega

/-- For q+1 the tests at amounts 2q+3 and 2q+2 both precede
the next payment. Times are relative to the previous payment. -/
theorem separated (q : Nat) :
    delay (q+1) (2*(q+1)) < delay (q+1) (2*q+1) ∧
    delay (q+1) (2*q+1) < 516+wait q+524 := by
  rw [delay,delay,wait,span_between,height,target_left,
    show 2*(q+1)+1=2*q+1+1+1 by omega,successor (2*q+1+1),successor (2*q+1)]
  omega

def walk (pad : Nat) (s : Nat → Bool) (n : Nat) (z : Row) : Nat → Row
  | 0 => z
  | i+1 =>
    let q := n-i
    let a := assign (walk pad s n z i) q pad (s q)
    run (run a 516) (wait (q-1))

variable {x y b n : Nat} {g u : Bool} {z : Row}

theorem Live.walked (o : Live x y g (mid n) u z) (s : Nat → Bool)
    (h : 2*n+2≤gap x y) (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b)
    (i : Nat) (l : i≤n) :
    ∃ v, Live x y g (mid (n-i)) v (walk (padding x y) s n z i) := by
  induction i with
  | zero => exact ⟨_,o⟩
  | succ i ih =>
    obtain ⟨v,a⟩ := ih (by omega)
    have t := (a.select (s (n-i)) hb).2.2.1
    rw [walk,show n-i-1=n-(i+1) by omega]
    have e : (mid (n-(i+1))).left≤(target (n-i)).left := by
      have p := span_between (n-(i+1))
      rw [show n-(i+1)+1=n-i by omega] at p;omega
    refine ⟨s (n-i),?_⟩
    rw [wait,show n-(i+1)+1=n-i by omega]
    exact t.advance (legal _ (by omega)) (RelayRate.later _) e

def payment (x y n : Nat) (g : Bool) (s : Nat → Bool) (i : Nat) :=
  let z := run (install x y g) (1040*pass x y (mid n))
  let q := n-i
  assign (walk (padding x y) s n z i) q (padding x y) (s q)

/-- For arbitrary choices s n, …, s 0 each odd round after the
first change receives the chosen amount. The next even round
receives the opposite rate before another choice can occur. -/
theorem independent (x y n : Nat) (g : Bool) (s : Nat → Bool) (h : 2*n+2≤gap x y)
    (b : Nat) (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) (i : Nat) (l : i≤n) :
    let q := n-i
    let a := payment x y n g s i
    current a b=some (add q (!s q)) ∧
    reads a b (padding x y) q (2*q) (s q) ∧
    (0<q → reads a b (padding x y) q (2*q-1) (!s q)) ∧
    (q=0 → ∀ t, detector.fires (run a t) ↔
      524+t=Choice.time (mid 0).left (padding x y) ∧ s 0=false) := by
  have o := enter (legal n h) (later n) g
  obtain ⟨v,r⟩ := o.walked s h hb i l
  let q := n-i
  have f := r.select (s q) hb
  have k := r.subsequent (s q) (by omega) hb (2*q) (by unfold q;omega)
  rw [odd,decide_eq_false (by omega),Bool.xor_false] at k
  refine ⟨f.1,k,?_,?_⟩
  · intro t
    have p := r.subsequent (s q) (by omega) hb (2*q-1) (by unfold q;omega)
    rw [odd,decide_eq_true (by unfold q;omega),Bool.xor_true] at p
    exact p
  intro j
  have t := f.2.2.2
  change n-i=0 at j
  rw [← j]
  exact t

end Rule30.Two.RelayRate
