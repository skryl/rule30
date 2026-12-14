import Rule30.SwitchLoad

/-!
A program change may be masked by the live selector. If selected,
it changes every following address and every following second write
through an arbitrarily long carry suffix. Both compared orbits are
ordinary evolutions from their prepared initial rows.
-/
namespace Rule30.Switch
open Diagonal.Packets
open Ground (right)

variable {p : Program} {k lim : Nat}

private theorem contribution (c : Card) (x d : Bool) :
    act {c with d:=d} x=(act c x ^^ (select c x && (d ^^ c.d))) := by
  rcases c with ⟨u,v,w,g,z⟩
  decide +revert +kernel

theorem through (h : Trail p (k+1)) (x d : Bool) (n : Nat) :
    eval (alter p k d) x (k+1+n)=
      (eval p x (k+1+n) ^^ (value p x k && (d ^^ (p k).d))) := by
  induction n with
  | zero =>
    rw [Nat.add_zero,eval,eval,altered_input,show alter p k d k={p k with d:=d} by simp [alter]]
    exact contribution _ _ _
  | succ n ih =>
    have same : alter p k d (k+1+n)=p (k+1+n) := by rw [alter,if_neg (by omega)]
    have g := h (k+1+n) (by omega)
    rw [← Nat.add_assoc,eval,eval,same,ih,(g.link _).output,(g.link _).output]
    simp [select,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem steered (h : Trail p (k+1)) (x d : Bool) (n s : Nat) (le : k+1+n≤lim) :
    Effect (right (row (alter p k d) x) (delay lim s+16*(k+1+n)))
      (ray (k+1+n)) (p (k+1+n))
      (eval p x (k+1+n) ^^ (value p x k && (d ^^ (p k).d))) := by
  have a := scheduled (alter p k d) x s le
  rwa [through h,show alter p k d (k+1+n)=p (k+1+n) by rw [alter,if_neg (by omega)]] at a

theorem twice (h : Trail p (k+1)) (x d : Bool) (n s : Nat) (le : k+1+n≤lim) :
    let r := right (row (alter p k d) x) (delay lim s+16*(k+1+n))
    let i := ray (k+1+n)
    let v := value p x (k+1+n) ^^ (value p x k && (d ^^ (p k).d))
    r (i-18)=(p (k+1+n)).d ∧ r (i-17)=(p (k+1+n)).c ∧
    right r 11 (i-17)=v ∧ right r 11 (i-18)=(!v) ∧ right r 12 (i-18)=v := by
  have a := steered h x d n s le
  have g := h (k+1+n) (by omega)
  refine ⟨a.oldLow,a.oldHigh,?_,?_,?_⟩
  · rw [a.high];simp only [value,select,Bool.xor_assoc]
  · rw [a.low,(g.link _).complementary];simp only [value,select,Bool.xor_assoc]
  · rw [a.rewrite,← show ∀ a b z, rewritten a b z=(a ^^ (b || z)) from fun _ _ _ => rfl,
      (g.link _).second]
    simp only [value,select,Bool.xor_assoc]

theorem following (h : Ends p k) : Trail p k := by
  intro j hj
  rw [h j hj]
  exact carry_idle

theorem one_site (h : Ends p k) (x : Bool) (active : eval p x k=true) :
    right (row (alter p k true) x) (16*k+12)=
      Forward.put (right (row p x) (16*k+12)) (ray k-18) false := by
  have a : value p x k=true := by rw [value,select,h k (by omega),active];rfl
  rw [selected p x _ _ a,active,post,rewire,middle,← Ground.add]
  rfl

theorem same_stock (h : Ends p k) (x d : Bool) :
    Ground.EqualTo (row (alter p k d) x) stock (-80-392*↑(k+1:Nat)) := by
  apply fixed (n:=k+1)
  intro j hj
  rw [alter,if_neg (by omega),h _ (by omega)]

end Rule30.Switch
