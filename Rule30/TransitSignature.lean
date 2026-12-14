import Rule30.TransitTimeBits
import Rule30.TransitAdmissible

/-!
An action of duration L has fixed Boolean differences. At cell
j = i + 2r, differentiate in i, i+1, i+3, ..., j-1. The answer
must be entry r of row L of Pascal's triangle modulo two.
-/
namespace Rule30.Controlled.Exact
open Arithmetic
open Transit.Integrals (pascal cube record)

def chain (i : Nat) : Nat → Test → Test
  | 0, f => delta i f
  | r+1, f => chain i r (delta (i+2*r+1) f)

def column (u : Transform) (j : Nat) : Test := fun x => !u x j

def Signature (m L : Nat) (u : Transform) : Prop :=
  ∀ i r, i+2*r < m → ∀ x, chain i r (column u (i+2*r)) x = pascal r L

theorem chain_cube (i r : Nat) (f : Test) (x : Tape) :
    chain i r f x = (cube i r f x ^^ cube i r f (Transit.Integrals.flip x i)) := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih => exact ih (delta _ f)

theorem recorded (m : Nat) (w : Transit.Word) : Signature m w.length (scan w) := by
  intro i r _ x
  rw [chain_cube]
  exact record i x w r

theorem delta_plus (j : Nat) (f g : Test) :
    delta j (plus f g) = plus (delta j f) (delta j g) := by
  funext x
  exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
    ((a ^^ c) ^^ (b ^^ d)) by decide) _ _ _ _

theorem chain_plus (i r : Nat) (f g : Test) :
    chain i r (plus f g) = plus (chain i r f) (chain i r g) := by
  induction r generalizing f g with
  | zero => exact delta_plus _ _ _
  | succ r ih => rw [chain,chain,chain,delta_plus,ih]

theorem chain_legal {j : Nat} {f : Test} (s : Small j f)
    (p : ∀ i r, i+2*(r+1) = j → ∀ x, chain i (r+1) f x = false) :
    Admissible j f := by
  induction j using Nat.strongRecOn generalizing f with
  | ind j ih =>
    match j with
    | 0 => exact s
    | 1 => exact s
    | j+2 =>
      have lo : Small j (delta (j+1) f) := by
        apply drop_last (small_delta s)
        intro x
        have z := p j 0 rfl x
        exact (show ∀ a b : Bool, (a ^^ b) = false → a=b by decide) _ _ z
      refine ⟨s,ih j (by omega) lo ?_⟩
      intro i r eq x
      have w := p i (r+1) (by omega) x
      rwa [chain,eq] at w

theorem compare_small {u v : Transform} (a : Unitriangular u) (b : Unitriangular v)
    (j : Nat) : Small j (plus (column u j) (column v j)) := by
  intro x y e
  have q := (a x y j e).trans (b x y j e).symm
  exact (show ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) →
    (!a ^^ !c) = (!b ^^ !d) by decide) _ _ _ _ q

theorem compare_legal {u v : Transform} {m L j : Nat}
    (a : Unitriangular u) (b : Unitriangular v)
    (p : Signature m L u) (q : Signature m L v) (lt : j < m) :
    Admissible j (plus (column u j) (column v j)) := by
  apply chain_legal (compare_small a b j)
  intro i r e x
  subst j
  rw [chain_plus,plus,p i (r+1) lt,q i (r+1) lt,Bool.xor_self]

theorem pascal_degree (r : Nat) : Transit.Time.Degree (pascal r) r := by
  intro t
  have u : Transit.Time.diff (pascal r) r = pascal 0 := by
    simpa using Transit.Integrals.repeated 0 r
  rw [Transit.Time.diff,u,Transit.Time.change,pascal,pascal,Bool.xor_self]

theorem pascal_mod {r h : Nat} (lt : r < 2^h) (t : Nat) :
    pascal r t = pascal r (t%2^h) := by
  have p := (pascal_degree r).period lt
  have add (s n : Nat) : pascal r (s+2^h*n) = pascal r s := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,p,ih]
  exact (congrArg (pascal r) (Nat.mod_add_div t (2^h))).symm.trans (add _ _)

theorem Signature.retime {m h L K : Nat} {g : Transform} (s : Signature m L g)
    (width : m ≤ 2^(h+1)) (eq : L%2^h = K%2^h) : Signature m K g := by
  intro i r le x
  have lt : r < 2^h := by rw [Nat.pow_succ] at width;omega
  rw [s i r le,pascal_mod lt L,pascal_mod lt K,eq]

end Rule30.Controlled.Exact
