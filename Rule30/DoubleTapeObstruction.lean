import Rule30.DoubleTapeBranch

/-! Three adjacent free bits cannot receive hold versus increment
at a common elapsed time by changing the upper context. For four
inputs spanning the higher pair, the XOR of the lowest outputs
flips on every tick, independent of that upper context. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler

abbrev Trials := Bool → Bool → Row

def Free (x : Trials) (j : Int) :=
  (∀ b c, x b c (j+2)=b ∧ x b c (j+1)=c) ∧
  ∀ b c k, j+2<k → x b c k=x false false k

def parity (x : Trials) (j : Int) (t : Nat) :=
  frame (x false false) t j ^^ frame (x false true) t j ^^
    frame (x true false) t j ^^ frame (x true true) t j

def number (x : Row) (j : Int) :=
  (x (j+2)).toNat+2*(x (j+1)).toNat+4*(x j).toNat

variable {x y : Trials} {j : Int}

private theorem variation {a b : Row} {k : Int} (hi : ∀ i>k, a i=b i) (t : Nat) :
    frame a t k=(a k ^^ (b k ^^ frame b t k)) := by
  by_cases eq : a k=b k
  · have same (i : Int) (lo : k≤i) : a i=b i := by
      by_cases e : i=k
      · subst i;exact eq
      exact hi i (by omega)
    rw [Ruler.same same t _ (Int.le_refl _),eq]
    cases b k <;> simp
  exact (show ∀ a b c d : Bool, a≠b → c≠d → c=(a ^^ (b ^^ d)) by decide) _ _ _ _
    eq (Ruler.front (show Rightmost a b k from ⟨eq,hi⟩) t).1

theorem Free.pair (h : Free x j) (t : Nat) (b c : Bool) :
    frame (x b c) t (j+2)=(b ^^ frame (x false false) t (j+2)) ∧
    frame (x b c) t (j+1)=(c ^^ frame (x b false) t (j+1)) := by
  have lower (k : Int) (lo : j+1<k) : x b c k=x b false k := by
    by_cases eq : k=j+2
    · rw [eq,(h.1 _ _).1,(h.1 _ _).1]
    exact (h.2 b c k (by omega)).trans (h.2 b false k (by omega)).symm
  constructor
  · rw [variation (h.2 b c) t,(h.1 _ _).1,(h.1 false false).1,Bool.false_xor]
  rw [variation lower t,(h.1 _ _).2,(h.1 b false).2,Bool.false_xor]

theorem Free.flip (h : Free x j) (t : Nat) : parity x j (t+1)=(!parity x j t) := by
  have step (b c : Bool) :
      frame (x b c) (t+1) j=(frame (x b c) t j ^^
        ((c ^^ frame (x b false) t (j+1)) || (b ^^ frame (x false false) t (j+2)))) := by
    rw [add,tick,(h.pair t b c).1,(h.pair t b c).2]
  rw [parity,step,step,step,step,parity]
  exact (show ∀ a b c d e f g : Bool,
    ((a ^^ ((false ^^ e) || (false ^^ g))) ^^ (b ^^ ((true ^^ e) || (false ^^ g))) ^^
     (c ^^ ((false ^^ f) || (true ^^ g))) ^^ (d ^^ ((true ^^ f) || (true ^^ g))))=
      (!(a ^^ b ^^ c ^^ d)) by decide) _ _ _ _ _ _ _

theorem Free.equal (a : Free x j) (b : Free y j)
    (same : ∀ r s, x r s j=y r s j) (t : Nat) : parity x j t=parity y j t := by
  induction t with
  | zero => simp only [parity,Ruler.origin,same]
  | succ t ih => rw [a.flip,b.flip,ih]

private def overflow (a b : Bool) (d : Fin 8) :=
  decide (4≤(a.toNat+2*b.toNat+d.val)%8)

private theorem highChange (a b : Row) (j : Int) (d : Fin 8)
    (eq : number b j=(number a j+d.val)%8) :
    b j=(a j ^^ overflow (a (j+2)) (a (j+1)) d) := by
  have all (p q r s u v : Bool) (k : Fin 8) :
      s.toNat+2*u.toNat+4*v.toNat=(p.toNat+2*q.toNat+4*r.toNat+k.val)%8 →
      v=(r ^^ overflow p q k) := by decide +revert +kernel
  exact all _ _ _ _ _ _ _ eq

set_option maxHeartbeats 4000000 in
private theorem oddParity (a : Free x j) (t : Nat) (d : Fin 8) (odd : d.val%2=1)
    (next : ∀ r s, number (frame (y r s) t) j=(number (frame (x r s) t) j+d.val)%8) :
    parity y j t=(!parity x j t) := by
  have step (r s : Bool) := highChange _ _ j d (next r s)
  have changeAt (r s : Bool) :
      frame (y r s) t j=(frame (x r s) t j ^^
        overflow (r ^^ frame (x false false) t (j+2)) (s ^^ frame (x r false) t (j+1)) d) := by
    rw [step,(a.pair t r s).1,(a.pair t r s).2]
  have test (a b c e f g h : Bool) (k : Fin 8) (ok : k.val%2=1) :
      ((a ^^ overflow (false ^^ h) (false ^^ f) k) ^^
       (b ^^ overflow (false ^^ h) (true ^^ f) k) ^^
       (c ^^ overflow (true ^^ h) (false ^^ g) k) ^^
       (e ^^ overflow (true ^^ h) (true ^^ g) k))=(!(a ^^ b ^^ c ^^ e)) := by
    decide +revert +kernel
  rw [parity,parity,changeAt,changeAt,changeAt,changeAt]
  exact test _ _ _ _ _ _ _ d odd

/-- Changing context cannot shift the values by any fixed odd amount
on the three adjacent cells at the same time. This includes hold
versus increment and hold versus decrement. Cells below them can
vary independently in every trial. -/
theorem noAdjacent (a : Free x j) (b : Free y j) (same : ∀ r s, x r s j=y r s j)
    (t : Nat) (d : Fin 8) (odd : d.val%2=1) :
    ¬∀ r s, number (frame (y r s) t) j=(number (frame (x r s) t) j+d.val)%8 := by
  intro next
  have e := oddParity a t d odd next
  rw [a.equal b same t] at e
  exact (show ∀ q : Bool, q≠(!q) by decide) _ e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
