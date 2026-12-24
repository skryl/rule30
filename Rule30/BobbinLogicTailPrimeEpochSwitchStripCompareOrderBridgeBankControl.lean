import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankBeyond

/-! At every higher tap, a pair of visits with identical lower
registers and opposite values of the loaded tap changes the decision.
A second pair reproduces both decisions on opposite old targets. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank
open Carrier (Agree ray)

variable {x : Row} {t n m : Nat} {w : Nat → Bool} {q : Bool}

theorem chooseVisit (h : installed x t n w q) (a : n<m) (s : Nat)
    (l : fromTime x t m≤s) :
    ∃u : Nat,s≤u ∧ u<s+dest x t m ∧
      source x u (dest x t m)≠source x (u+span n) (dest x t m) := by
  let j := dest x t m
  have v : tap n<j := beyond h a
  have z := invert h s (by unfold fromTime at l;omega)
  apply Classical.byContradiction
  intro bad
  have g : samePair x x s (s+span n) (↑j-2) j := by
    intro i b
    have f : source x (s+i) j=source x (s+i+span n) j :=
      Classical.byContradiction (fun e => bad ⟨s+i,by omega,by change _<s+j;omega,e⟩)
    rw [show (↑j:Int)-2+1=↑j-1 by omega,
      show s+span n+i=s+i+span n by omega]
    exact ⟨f,(active h m _ (by omega)).zero.trans (active h m _ (by omega)).zero.symm⟩
  have c := g.recover (by omega) (tap n) (by omega) (by omega)
  rw [z.1] at c
  exact (show ∀b : Bool,b≠(!b) by decide) _ c

def writes (x : Row) (i j u : Nat) (b r sign : Bool) :=
  ray x u i=b ∧ ray x u j=r ∧ source x u j=(b ^^ sign) ∧
    ray x (u+1) j=(r ^^ (b ^^ sign))

private theorem targetChoice (h : installed x t n w q) (a : n<m) (u : Nat)
    (l : fromTime x t m≤u) (r : Bool) :
    let j := dest x t m
    ∃v : Nat,(v=u ∨ v=u+span m) ∧
      Agree (↑(tap n)) (ray x v) (ray x u) ∧
      ray x v j=r ∧ source x v j=source x u j := by
  let j := dest x t m
  have g := active h m u l
  by_cases e : ray x u j=r
  · exact ⟨u,Or.inl rfl,fun _ _ => rfl,e,rfl⟩
  have b := beyond h a
  refine ⟨u+span m,Or.inr rfl,fun _ w => g.lower _ (by omega),?_,g.lower _ (by omega)⟩
  exact g.flip.trans ((show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ e)

def independentGate (x : Row) (i j a b s : Nat) :=
  ∃u : Nat,s≤u ∧ u<s+j ∧ ∃sign : Bool,
    ∀q r : Bool,∃v : Nat,(v=u ∨ v=u+a ∨ v=u+b ∨ v=u+a+b) ∧
      Agree (↑i-1) (ray x v) (ray x u) ∧ writes x i j v q r sign

theorem gate (h : installed x t n w q) (a : n<m) (s : Nat) (l : fromTime x t m≤s) :
    independentGate x (tap n) (dest x t m) (span n) (span m) s := by
  obtain ⟨u,lo,hi,f⟩ := chooseVisit h a s l
  let i := tap n
  let j := dest x t m
  let sig := ray x u i ^^ source x u j
  have e := invert h u (by unfold fromTime at l;omega)
  refine ⟨u,lo,hi,sig,?_⟩
  intro b r
  obtain ⟨k,d,g,c,z⟩ :
      ∃k : Nat,(k=u ∨ k=u+span n) ∧ Agree (↑i-1) (ray x k) (ray x u) ∧
        ray x k i=b ∧ source x k j=(b ^^ sig) := by
    by_cases p : ray x u i=b
    · refine ⟨u,Or.inl rfl,fun _ _ => rfl,p,?_⟩
      unfold sig
      rw [p,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
    refine ⟨u+span n,Or.inr rfl,e.2,e.1.trans
      ((show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ p),?_⟩
    exact (show ∀x y b c : Bool,x≠y → b≠c → c=(y ^^ (x ^^ b)) by decide) _ _ _ _ p f
  have lk : fromTime x t m≤k := by omega
  obtain ⟨v,dv,same,old,op⟩ := targetChoice h a k lk r
  have lv : fromTime x t m≤v := by omega
  have choice : source x v j=(b ^^ sig) := op.trans z
  refine ⟨v,by omega,fun p r => (same p (by omega)).trans (g p r),
    (same _ (by omega)).trans c,old,choice,?_⟩
  exact (active h m v lv).write.trans (by rw [old]; exact congrArg (fun c : Bool => r ^^ c) choice)

theorem everyRank (h : installed x t n w q) :
    ∀j s : Nat,∃m u : Nat,n<m ∧ j<dest x t m ∧ s≤u ∧
      independentGate x (tap n) (dest x t m) (span n) (span m) u := by
  intro j s
  have g (r : Nat) : r≤dest x t r := by
    induction r with
    | zero => omega
    | succ r ih => have e := deeper h r;omega
  let m := n+j+1
  exact ⟨m,max s (fromTime x t m),by unfold m;omega,
    Nat.lt_of_lt_of_le (by unfold m;omega) (g _),by omega,gate h (by unfold m;omega) _ (by omega)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank
