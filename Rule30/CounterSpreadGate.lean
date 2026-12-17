import Rule30.CounterSpread

/-!
At a settled digit in the first copy the middle gate input stays
zero, and a half-period reverses the digit. No clock, zero separator,
or periodicity is needed in the second copy.
-/
namespace Rule30.CounterSpread
open Carrier Clock

variable {x y : Row} {t d p j : Nat}

theorem backward (a : Int) (d : Nat)
    (h : ∀ r : Nat, t ≤ r → r ≤ t+d →
      ray x r (a+d) = ray y r (a+d) ∧ ray x r (a+d+1) = ray y r (a+d+1)) :
    ray x t a=ray y t a := by
  induction d with
  | zero => simpa using (h t (by omega) (by omega)).1
  | succ d ih =>
    apply ih
    intro r u v
    obtain ⟨e,f⟩ := h r u (by omega)
    have g := (h (r+1) (by omega) (by omega)).2
    rw [advance,advance,localRule,localRule,Int.add_sub_cancel,e,f,
      Bool.xor_left_inj,show a+↑(d+1:Nat)+1-2=a+↑d by omega] at g
    exact ⟨g,by rw [show a+↑d+1=a+↑(d+1:Nat) by omega];exact e⟩

private theorem localCheck :
    ∀ a b c e f : Bool,
    ((localRule a false b ^^ localRule c e f) = (b ^^ f)) →
      (a ^^ c) = (e && !f) := by decide +kernel

theorem balance (k : Int) (t : Nat) (h : ray x t (k-1)=false)
    (g : gap x y k (t+1)=gap x y k t) :
    gap x y (k-2) t = (ray y t (k-1) && !ray y t k) := by
  rw [gap,gap,advance,advance,h] at g
  exact localCheck _ _ _ _ _ g

theorem flatPair (h : Tap x p j) (r : (j-1)*p≤t) (l : p<d)
    (a : Flat x y (j-2:Int) t d) (b : Flat x y (j-1:Int) t d)
    (c : Flat x y j t d) :
    ∀ u : Nat, t≤u → u≤t+d →
      ray x u (j-2:Int)=ray y u (j-2:Int) ∧ ray x u (j-1:Int)=ray y u (j-1:Int) := by
  have e := balance (x:=x) (y:=y) j t (h.guard r) (c _ (by omega) (by omega))
  have f := balance (x:=x) (y:=y) j (t+p) (h.guard (by omega))
    ((c _ (by omega) (by omega)).trans (c _ (by omega) (by omega)).symm)
  rw [a _ (by omega) (by omega),e] at f
  have z := b (t+p) (by omega) (by omega)
  have v := c (t+p) (by omega) (by omega)
  rw [gap,gap,h.guard r,h.guard (by omega)] at z
  rw [gap,gap,h.flip _ r] at v
  have g : ray y t (j-1:Int)=false := by
    apply (show ∀ a b c d k : Bool, (false ^^ b)=(false ^^ a) →
      ((!k) ^^ d)=(k ^^ c) → (a && !c)=(b && !d) → a=false by decide)
      _ _ _ _ _ z v f
  rw [g,Bool.false_and] at e
  intro u m n
  constructor
  · exact same.mp ((a _ m n).trans e)
  apply same.mp
  rw [b _ m n,gap,g,h.guard r]
  rfl

end Rule30.CounterSpread
