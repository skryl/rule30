import Rule30.ForwardLoomBobbinAction

/-! Finite differences along arbitrary triangular translations.
On k digits every modulo-five function vanishes after 5^k such
differences. Translation of the last digit commutes with the action. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Action

abbrev Test := Tape → Digit
def diff (f : Test) (w : Tape) : Test := fun x=>f x-f (act w x)
def lastDiff (f : Test) (x : Tape) :=
  f (x.dropLast++[x.getLast?.getD 0+1])-f x

def Vanish (k : Nat) : Nat → Test → Prop
  | 0,f => ∀x,x.length=k → f x=0
  | n+1,f => ∀w,Vanish k n (diff f w)

variable {k m n : Nat} {f g : Test}

theorem Vanish.agree (a : Vanish k n f) (b : ∀x,x.length=k → f x=g x) :
    Vanish k n g := by
  induction n generalizing f g with
  | zero => intro x l;rw [←b x l,a x l]
  | succ n ih =>
    intro w
    apply ih (a w)
    intro x l
    rw [diff,diff,b x l,b (act w x) (by rw [length,l])]

theorem delta (f : Test) (xs : Tape) (p : Digit) :
    lastDiff f (xs++[p])=f (xs++[p+1])-f (xs++[p]) := by
  simp [lastDiff]

theorem commute (f : Test) (w xs : Tape) (p : Digit) :
    diff (lastDiff f) w (xs++[p])=lastDiff (diff f w) (xs++[p]) := by
  have c (a b : Digit) : a+b+1=a+1+b := by decide +revert
  have r (a b c d : Digit) : a-b-(c-d)=a-c-(b-d) := by decide +revert
  rw [diff,delta,delta,last,delta,c,diff,diff,last,last,r]

theorem lower (k : Nat) (n : Nat) (h : ∀f,Vanish k n f)
    (a : Vanish (k+1) 0 (lastDiff g)) : Vanish (k+1) n g := by
  have e (x : Tape) (l : x.length=k) (p : Digit) :
      g (x++[0])=g (x++[p]) := by
    have b (p : Digit) : g (x++[p])=g (x++[p+1]) := by
      have v := a (x++[p]) (by simp [l])
      rw [delta] at v
      exact (show ∀d c : Digit,c-d=0 → d=c by decide) _ _ v
    have c : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 := (show ∀p : Digit,p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 by decide) p
    rcases c with rfl|rfl|rfl|rfl|rfl
    · rfl
    · exact b 0
    · exact (b 0).trans (b 1)
    · exact (b 0).trans ((b 1).trans (b 2))
    exact (b 0).trans ((b 1).trans ((b 2).trans (b 3)))
  have t (i : Nat) (f g : Test) (q : Vanish k i f)
      (u : ∀x,x.length=k → ∀p,f x=g (x++[p])) : Vanish (k+1) i g := by
    induction i generalizing f g with
    | zero =>
      intro z l
      obtain ⟨x,p,rfl,d⟩ := split l
      exact (u x d p).symm.trans (q x d)
    | succ i ih =>
      intro w
      refine ih _ _ (q w) ?_
      intro x l p
      rw [diff,diff,last,u x l p,u (act w x) (by rw [length,l]) (p+shift w x)]
  exact t n (fun x=>g (x++[0])) g (h _) e

theorem raise (k n : Nat) (h : ∀f,Vanish k n f)
    (a : Vanish (k+1) m (lastDiff g)) : Vanish (k+1) (n+m) g := by
  induction m generalizing g with
  | zero => exact lower k n h a
  | succ m ih =>
    intro w
    apply ih
    apply Vanish.agree (a w)
    intro x l
    obtain ⟨y,p,rfl,_⟩ := split l
    exact commute _ _ _ _

private def d2 (a b c : Digit) := c-b-(b-a)
private def d3 (a b c d : Digit) := d2 b c d-d2 a b c
private def d4 (a b c d e : Digit) := d3 b c d e-d3 a b c d
set_option maxHeartbeats 900000 in
private theorem sum (a b c d e : Digit) : d4 b c d e a-d4 a b c d e=0 := by
  decide +revert

theorem cancel (k : Nat) (f : Test) :
    Vanish (k+1) 0 (lastDiff (lastDiff (lastDiff (lastDiff (lastDiff f))))) := by
  intro z l
  obtain ⟨x,p,rfl,_⟩ := split l
  have a (p : Digit) : p+1+1+1+1+1=p := by decide +revert
  simp only [delta,a]
  exact sum _ _ _ _ _

theorem vanished (k : Nat) (f : Test) : Vanish k (5^k) f := by
  induction k generalizing f with
  | zero =>
    intro w x l
    rw [List.eq_nil_of_length_eq_zero l,diff,act]
    exact (show ∀p : Digit,p-p=0 by decide) _
  | succ k ih =>
    have a := cancel k f
    have b := raise k _ ih a
    have c := raise k _ ih b
    have d := raise k _ ih c
    have e := raise k _ ih d
    have j := raise k _ ih e
    rw [Nat.pow_succ,show 5^k*5=5^k+(5^k+(5^k+(5^k+(5^k+0)))) by omega]
    exact j

end Rule30.ForwardLoom.Bobbin.Fifo.Action
