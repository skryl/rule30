import Rule30.DoubleRelayRadixPath

/-!
The geometric schedule depends on the upper part of the amount.
Each arithmetic pass can be executed for every digit on the same
schedule, even though the source instruction counts may differ.
-/
namespace Rule30.Two.RelayRadix
open RelayDigit (Job low)

theorem prepare {out : Digit} (h : Table) (x : Nat) (a : Digit) :
    Path h out (source (.load (x+1) 0) a) (count h (.load (x+1) 0) a)
      (source (.pair (x+1) 0) a) := by
  have g := enter (out:=out) h (4*(x+1)) a
  have v := startPairs (out:=out) h (8*((x+1)/2)) (half (low (x+1)) a) a.2
  have eq : 8*((x+1)/2)+(2*value (half (low (x+1)) a)+a.2.toNat)=4*(x+1)+value a := by
    unfold half low value
    by_cases t : (x+1)%2=1 <;> simp [t] <;> omega
  rw [eq] at v
  have f := g.after v
  rw [source,source,count]
  simp only [Nat.mul_zero,Nat.zero_add,← Nat.add_assoc] at f ⊢
  exact f

theorem pairs {out : Digit} (h : Table) (n u : Nat) (a : Digit) :
    Path h out (source (.pair (n+2) u) a) 12 (source (.pair n (u+1)) a) := by
  have g := eight (out:=out) h (8*(n/2)) (4*u+value (half (low n) a)) (half (low n) a) a.2
  rw [source,source,show low (n+2)=low n by unfold low;rw [show (n+2)%2=n%2 by omega],
    show 8*((n+2)/2)=8*(n/2)+8 by omega,
    show 4*(u+1)+value (half (low n) a)=4*u+value (half (low n) a)+4 by omega]
  exact g

theorem table (h : Table) (j : Job) (a : Digit) (l : j.done=false) :
    Path h (j.apply (compile h) a) (source j a) (count h j a) (source j.next (j.apply (compile h) a)) := by
  cases j with
  | load x y =>
    cases x with
    | zero =>
      cases y with
      | zero => contradiction
      | succ y =>
        have s := firstFour (out:=a) h (4*y+value a)
        rw [show 4*y+value a+4=4*(y+1)+value a by omega] at s
        exact s
    | succ x =>
      cases y with
      | zero => exact prepare _ _ _
      | succ y =>
        have f := four (out:=a) h (4*(x+1)) (4*y+value a)
        rw [show 4*y+value a+4=4*(y+1)+value a by omega,
          show 4*(x+1)+4=4*(x+1+1) by omega] at f
        exact f
  | pair n u =>
    rcases n with _|(_|n)
    · have g := close h u a false
      rw [Job.apply,Job.turn]
      change Path _ (RelayDigit.advance (compile h) false a) _ _ (source _ (RelayDigit.advance (compile h) false a))
      rw [compiled];exact g
    · have g := close h u a true
      rw [Job.apply,Job.turn]
      change Path _ (RelayDigit.advance (compile h) true a) _ _ (source _ (RelayDigit.advance (compile h) true a))
      rw [compiled];exact g
    exact pairs _ _ _ _

theorem finalStep (h : Table) (j : Job) (a : Digit) (l : j.done=true) :
    source j a=emptied a ∧ count h j a=1 ∧ perform h (source j a)=finish h a := by
  have e : j=.load 0 0 := by
    cases j
    case' load x y => cases x <;> cases y
    all_goals first | rfl | contradiction
  rw [e];exact ⟨rfl,rfl,rfl⟩

end Rule30.Two.RelayRadix
