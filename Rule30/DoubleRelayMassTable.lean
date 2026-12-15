import Rule30.DoubleRelayMassPath

/-!
The normalized schedule is valid for both rates. Inside a conversion
period, X falls by its own group size and Y rises by the other size.
-/
namespace Rule30.Two.RelayMass
open RelayDigit (Job low)
open RelayRadix (Digit spin half value)

theorem input (x y : Nat) (a : Digit) :
    Path (source (.load x (y+1)) a) (count (.load x (y+1)) a)
      (source (.load (x+1) y) a) := by
  have e : source (.load x (y+1)) a=loading x (y+1) a ∧
      count (.load x (y+1)) a=3*credit a.1+(if y=0 then residual a else 0) :=
    by cases x <;> exact ⟨rfl,rfl⟩
  rw [e.1,e.2]
  cases y with
  | zero =>
    rw [if_pos rfl]
    apply (block x 0 a).after
    simp only [source,tested,donor,weight,Nat.mul_zero,Nat.zero_add]
    exact remainder _ _ _
  | succ y =>
    have g := block x (y+1) a
    simp [source,loading] at g ⊢
    exact g

theorem balance (w : Nat) (a : Digit) :
    donor w a=weight w a/2 ∧
    donor w a=stride a.1*(w/2)+bias (half (low w) a) ∧
    value (half (low w) a)=donor w a%4 ∧ weight w a%2=a.2.toNat := by
  rcases a with ⟨h,r⟩
  cases h <;> cases r <;> by_cases b : w%2=1 <;>
    simp [donor,weight,stride,credit,bias,half,low,value,Bool.toNat,b] <;> omega

theorem prepare (w : Nat) (a : Digit) :
    Path (tested w a) (settle w a) (ledger w 0 a) := by
  let v := half (low w) a
  let r := stepDigitOn (low w) a
  have f := paid true a.1 r (stride a.1*(w/2)) 0 (bias v) (by have := small v;omega)
  rw [tested,settle,(balance w a).2.1,show ∀ i j : Nat, 1+i+j=i+j+1 by intros;omega]
  apply Path.more
  · unfold test;split <;> simp
  simp only [ledger,weight,Nat.mul_zero]
  have g : perform ⟨test v a.2,stride a.1*(w/2)+bias v,0⟩=
      ⟨taking true a.1 r (bias v),stride a.1*(w/2)+bias v,0⟩ := by
    unfold test r stepDigitOn RelayRadix.apply
    split
    · rename_i k;rw [k];rfl
    rename_i k;rw [show a.2=false by simpa using k];rfl
  rw [g]
  exact f

theorem pairs (n u : Nat) (a : Digit) :
    Path (ledger (n+2) u a) (stride a.1+stride a.2) (ledger n (u+1) a) := by
  let r := stepDigitOn (low n) a
  have f := transfer a.1 r (stride a.1*(n/2)) (weight u r)
  have eq : weight (u+1) r=weight u r+stride r.1 := by
    rw [weight,weight,Nat.mul_succ];omega
  rw [ledger,ledger,show low (n+2)=low n by unfold low;rw [show (n+2)%2=n%2 by omega],
    show (n+2)/2=n/2+1 by omega,Nat.mul_succ]
  rw [eq]
  exact f

theorem endLoad (u : Nat) (a : Digit) :
    Path (entry u a) (if u=0 then value a else 0) (source (.load 0 u) a) := by
  cases u with
  | zero => exact residualPaid a
  | succ u => rw [if_neg (by omega),source,loading,if_pos rfl,Nat.mul_zero];exact .nil

theorem close (h : Bool) (u : Nat) (a : Digit) :
    Path ⟨.pull h a,0,weight u a⟩ (1+(if u=0 then value a else 0)) (source (.load 0 u) a) := by
  rw [Nat.add_comm]
  exact .more (by simp) (endLoad u a)

theorem table (j : Job) (a : Digit) (l : j.done=false) :
    Path (source j a) (count j a) (source j.next (j.apply tape a)) := by
  cases j with
  | load x y =>
    cases y with
    | zero =>
      cases x with
      | zero => contradiction
      | succ x => exact prepare _ _
    | succ y => cases x <;> exact input _ _ _
  | pair n u =>
    rcases n with _|(_|n)
    · rw [Job.apply,Job.turn]
      change Path _ _ (source _ (RelayDigit.advance (RelayRadix.compile spin) false a))
      rw [RelayRadix.compiled]
      simpa only [source,ledger,Nat.mul_zero,show 0/2=0 from rfl] using
        close a.1 u (stepDigitOn (low 0) a)
    · rw [Job.apply,Job.turn]
      change Path _ _ (source _ (RelayDigit.advance (RelayRadix.compile spin) true a))
      rw [RelayRadix.compiled]
      simpa only [source,ledger,Nat.mul_zero,show 1/2=0 from rfl] using
        close a.1 u (stepDigitOn (low 1) a)
    exact pairs _ _ _

theorem finalStep (j : Job) (a : Digit) (l : j.done=true) :
    source j a=emptied a ∧ count j a=1 ∧ perform (source j a)=finish a := by
  have e : j=.load 0 0 := by
    cases j
    case' load x y => cases x <;> cases y
    all_goals first | rfl | contradiction
  rw [e];exact ⟨rfl,rfl,rfl⟩

end Rule30.Two.RelayMass
