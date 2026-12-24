import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanChainWord

/-! XOR over all lower phases. A four-tick translation removes
the first entry and adds its complement. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain

abbrev Table := Nat → Bool

def total (f : Table) : Nat → Bool
  | 0 => false
  | n+1 => total f n ^^ f n

theorem add (f g : Table) (n : Nat) :
    total (fun i => f i ^^ g i) n=(total f n ^^ total g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,total,ih]
    exact (show ∀a b c d : Bool,(a ^^ b ^^ (c ^^ d))=(a ^^ c ^^ (b ^^ d)) by decide) _ _ _ _

theorem split (f : Table) (n k : Nat) :
    total f (n+k)=(total f n ^^ total (fun i => f (i+n)) k) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [←Nat.add_assoc,total,ih,total,Nat.add_comm k n,Bool.xor_assoc]

theorem slide (f : Table) (n : Nat) :
    total (fun i => f (i+1)) n=(total f n ^^ f 0 ^^ f n) := by
  have g := split f 1 n
  rw [Nat.add_comm,total f (n+1),total f 1,total f 0,Bool.false_xor] at g
  exact (show ∀a b c d : Bool,(a ^^ b)=(c ^^ d) → d=(a ^^ c ^^ b) by decide) _ _ _ _ g

theorem someTrue {f : Table} {n : Nat} (e : total f n=true) :
    ∃r : Nat,r<n ∧ f r=true := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    cases h : f n with
    | true => exact ⟨n,Nat.lt_succ_self _,h⟩
    | false =>
      rw [total,h,Bool.xor_false] at e
      obtain ⟨r,b,c⟩ := ih e
      exact ⟨r,by omega,c⟩

def full (n t : Nat) := total (state n t) (count n)

def demand (n t : Nat) := total (pulse n t) (count n)

theorem polarity (n t : Nat) (l : ready n≤t) : full n (t+4)=(!full n t) := by
  have h : state n (t+4)=fun w => state n t (w+1) := funext (four n t)
  have f : state n t (count n)=(!state n t 0) := by simpa using flip n t 0 l
  rw [full,full,h,slide,f]
  exact (show ∀a b : Bool,(a ^^ b ^^ (!b))=(!a) by decide) _ _

theorem successive (n t : Nat) (l : ready n≤t) :
    full n (t+1)=(full n t ^^ demand n t) := by
  have h : state n (t+1)=fun w => state n t w ^^ pulse n t w := funext (fun w => write n t w l)
  rw [full,full,demand,h,add]

theorem delta (n t : Nat) (l : ready n≤t) :
    demand n t=(full n t ^^ full n (t+1)) := by
  rw [successive _ _ l,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

theorem regular (n t : Nat) (l : ready n≤t) : demand n (t+4)=demand n t := by
  rw [delta _ _ (by omega),delta _ _ l,polarity _ _ l,
    show t+4+1=t+1+4 by omega,polarity _ _ (by omega)]
  exact (show ∀a b : Bool,((!a) ^^ (!b))=(a ^^ b) by decide) _ _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain
