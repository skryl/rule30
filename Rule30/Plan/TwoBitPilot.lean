import Rule30.Plan.TwoBit

/-! Connect the suffix obstruction to the actual padded program. -/
namespace Rule30.Plan.TwoBit
open Planes

inductive Symbol where
  | bit (value : Bool)
  | gap
  | stop
  deriving DecidableEq

/-- A partial decoder. A symbol can have many representatives. -/
structure Dictionary where
  zero : Pair
  one : Pair
  last : Pair
  read : Pair → Option Symbol
  zero_ok : read zero = some (.bit false)
  one_ok : read one = some (.bit true)
  last_ok : read last = some .stop

def Dictionary.initial (d : Dictionary) (w : List Bool) :=
  w.flatMap (fun bit => bits (if bit then d.one else d.zero)) ++ bits d.last

def Dictionary.after (d : Dictionary) (tau : Nat) (l r : Row) (w : List Bool) :=
  run (plant l r (d.initial w)) (tau*w.length + 2)

def expected (w : List Bool) : List Symbol :=
  (pilot.advance (pilot.start w)).cells.map (fun x => x.elim .gap Symbol.bit) ++ [.stop]

def block (x : Row) (j : Nat) : Pair := (x (2*j), x (2*j+1))

/-- Only the first pass on the six nonempty words of length at most two.
None of these passes fires. No conditions on the header or detector. -/
def Dictionary.succeeds (d : Dictionary) (tau : Nat) (l r : Row) : Prop :=
  ∀ w : List Bool, 1 ≤ w.length → w.length ≤ 2 → ¬ pilot.reports (pilot.start w) →
    ∀ j s, (expected w)[j]? = some s → d.read (block (d.after tau l r w) j) = some s

private theorem four_words (z o e g p : Pair) (h : distinct z o e g) :
    p = z ∨ p = o ∨ p = e ∨ p = g := by
  unfold distinct at h
  rcases z with ⟨a,b⟩
  rcases o with ⟨c,d⟩
  rcases e with ⟨i,j⟩
  rcases g with ⟨k,l⟩
  rcases p with ⟨m,n⟩
  decide +revert +kernel

private theorem six (x : Row) (j : Nat) (a b c : Pair)
    (ha : block x j = a) (hb : block x (j+1) = b) (hc : block x (j+2) = c) :
    slice x (2*j) 6 = bits a ++ bits b ++ bits c := by
  subst a b c
  simp [slice, bits, block]
  repeat' first | constructor | congr 1 <;> omega

/-- Even an arbitrary, partial two-bit lookup table cannot realize the
first silent pass on all six inputs for either proposed clock. -/
theorem no_dictionary {tau : Nat} (clock : tau = 4 ∨ tau = 6) (d : Dictionary) (l r : Row) :
    ¬ d.succeeds tau l r := by
  intro h
  have h0 := h [false] (by decide) (by decide) (by unfold Target.reports; decide)
  have h1 := h [true] (by decide) (by decide) (by unfold Target.reports; decide)
  have h00 := h [false,false] (by decide) (by decide) (by unfold Target.reports; decide)
  have h01 := h [false,true] (by decide) (by decide) (by unfold Target.reports; decide)
  have h10 := h [true,false] (by decide) (by decide) (by unfold Target.reports; decide)
  have h11 := h [true,true] (by decide) (by decide) (by unfold Target.reports; decide)
  let g := block (d.after tau l r [false]) 0
  have gap : d.read g = some .gap := h0 0 .gap rfl
  have hz := d.zero_ok
  have ho := d.one_ok
  have he := d.last_ok
  have diff : distinct d.zero d.one d.last g := by
    unfold distinct
    repeat' first | constructor | intro eq; have := congrArg d.read eq; simp_all
  have same {p q : Pair} {s : Symbol}
      (hp : d.read p = some s) (hq : d.read q = some s) : p = q := by
    rcases four_words _ _ _ _ p diff with rfl | rfl | rfl | rfl <;>
      rcases four_words _ _ _ _ q diff with rfl | rfl | rfl | rfl <;>
      simp_all
  apply impossible clock l r d.zero d.one d.last g diff
  have h0' := six (d.after tau l r [false]) 0 g g d.last
    rfl (same (h0 1 .gap rfl) gap) (same (h0 2 .stop rfl) he)
  have h1' := six (d.after tau l r [true]) 0 d.one d.zero d.last
    (same (h1 0 _ rfl) ho) (same (h1 1 _ rfl) hz) (same (h1 2 _ rfl) he)
  have h00' := six (d.after tau l r [false,false]) 2 g g d.last
    (same (h00 2 _ rfl) gap) (same (h00 3 _ rfl) gap) (same (h00 4 _ rfl) he)
  have h01' := six (d.after tau l r [false,true]) 2 d.zero d.one d.last
    (same (h01 2 _ rfl) hz) (same (h01 3 _ rfl) ho) (same (h01 4 _ rfl) he)
  have h10' := six (d.after tau l r [true,false]) 2 g g d.last
    (same (h10 2 _ rfl) gap) (same (h10 3 _ rfl) gap) (same (h10 4 _ rfl) he)
  have h11' := six (d.after tau l r [true,true]) 2 d.zero d.one d.last
    (same (h11 2 _ rfl) hz) (same (h11 3 _ rfl) ho) (same (h11 4 _ rfl) he)
  simp only [Dictionary.after, List.length_cons, List.length_nil, show tau*(0+1) = tau by omega,
    show tau*(0+1+1) = 2*tau by omega] at h0' h1' h00' h01' h10' h11'
  exact ⟨h0',h1',h00',h01',h10',h11'⟩

end Rule30.Plan.TwoBit
