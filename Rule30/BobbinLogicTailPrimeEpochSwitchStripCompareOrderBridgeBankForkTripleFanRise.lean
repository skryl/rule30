import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanTransfer

/-! Impose a stronger condition than a cubic write signal.
At the selected instant the prior target table has even parity
and the new raw target table has odd parity. A cubic term is
therefore acquired at that very step. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
open Carrier (ray)

def current (n t : Nat) (a b z : Bool) := Trio.bit (Packed.encode a b z) (destination n) t

theorem currentAt (n t : Nat) (a b z : Bool) :
    current n t a b z=value n (t+4*phase a b z) := by
  rw [current,same,Trio.bit,←Carrier.add,Nat.add_comm]
  rfl

theorem oldTable (n t : Nat) : odd (current n t)=fold (value n) t := by
  simp only [odd,sensitivity,currentAt]
  rfl

theorem derived (n t : Nat) (l : ready (n+1)≤t) :
    odd (control n t)=(odd (current n t) ^^ odd (current n (t+1))) := by
  rw [parityAt n t l,difference,oldTable,oldTable]

theorem complement (n t : Nat) (l : ready (n+1)≤t) (a b z : Bool) :
    current n (t+width (n+1)) a b z=(!current n t a b z) :=
  (active n t l a b z).flip

theorem recurring (n t : Nat) (l : ready (n+1)≤t) :
    odd (current n (t+width (n+1)))=odd (current n t) := by
  have g : ∀a b : Bool,sensitivity (current n (t+width (n+1))) a b=
      sensitivity (current n t) a b := by
    intro a b
    rw [sensitivity,sensitivity,complement n t l,complement n t l]
    exact (show ∀x y : Bool,((!x) ^^ (!y))=(x ^^ y) by decide) _ _
  simp only [odd,g]

def rises (n t : Nat) :=
  odd (current n t)=false ∧ odd (current n (t+1))=true

theorem nonlinear {n t : Nat} (l : ready (n+1)≤t) (r : rises n t) :
    odd (control n t)=true := by
  rw [derived n t l,r.1,r.2,Bool.false_xor]

private theorem between (n a b : Nat) (l : a≤b) (g : odd (current n a)=false)
    (h : odd (current n b)=true) :
    ∃t : Nat,a≤t ∧ t<b ∧ rises n t := by
  induction l with
  | refl => rw [g] at h;contradiction
  | step l ih =>
    rename_i k
    cases c : odd (current n k) with
    | false => exact ⟨k,l,by omega,c,h⟩
    | true =>
      obtain ⟨u,d,e,v⟩ := ih c
      exact ⟨u,d,by omega,v⟩

theorem existsRise (n t : Nat) (l : ready (n+1)≤t) :
    ∃u : Nat,t≤u ∧ u<t+width (n+1) ∧ rises n u := by
  obtain ⟨q,a,b,z⟩ := existsGate n t l
  rw [derived _ _ (Nat.le_trans l a)] at z
  cases h : odd (current n q) with
  | false =>
    rw [h,Bool.false_xor] at z
    exact ⟨q,a,b,h,z⟩
  | true =>
    have c : odd (current n (q+1))=false :=
      (show ∀x y : Bool,(x ^^ y)=true → x=true → y=false by decide) _ _ z h
    cases e : odd (current n t) with
    | false =>
      obtain ⟨v,d,f,g⟩ := between _ _ _ a e h
      exact ⟨v,d,by omega,g⟩
    | true =>
      have g := (recurring _ _ l).trans e
      obtain ⟨v,d,f,k⟩ := between _ _ _ b c g
      exact ⟨v,by omega,f,k⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Wave
