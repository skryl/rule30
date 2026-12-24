import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanChain

/-! Decompose every finite input into its lower phase, the
current bit, the following bit and the entire unused suffix.
The suffix leaves all earlier observations unchanged. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain
open Carrier (ray Agree)

def place (n w : Nat) (c : Bool) := if c then w+count n else w

def word (n w : Nat) (c e : Bool) (h : Nat) :=
  place (n+1) (place n w c) e+count (n+2)*h

theorem parts (n w : Nat) (l : w<count (n+1)) :
    ∃r : Nat,∃c : Bool,r<count n ∧ w=place n r c := by
  by_cases e : w<count n
  · exact ⟨w,false,e,rfl⟩
  rw [double] at l
  exact ⟨w-count n,true,by omega,(Nat.sub_add_cancel (Nat.le_of_not_lt e)).symm⟩

theorem divided (n w : Nat) : ∃r : Nat,∃c e : Bool,∃h : Nat,r<count n ∧ w=word n r c e h := by
  obtain ⟨s,e,l,a⟩ := parts (n+1) _ (Nat.mod_lt w (nonzero (n+2)))
  obtain ⟨r,c,y,b⟩ := parts n s l
  refine ⟨r,c,e,w/count (n+2),y,?_⟩
  rw [word,←b,←a,Nat.mod_add_div]

theorem slot (n t w : Nat) (c : Bool) (l : ready n≤t) :
    state n t (place n w c)=(state n t w ^^ c) ∧ pulse n t (place n w c)=pulse n t w := by
  cases c
  · simp [place]
  simp only [place,if_true,flip _ _ _ l,Bool.xor_true,true_and]
  exact lower n t w l _ (by omega)

theorem sameBelow (n t w k : Nat) (l : ready n≤t) :
    Agree (↑(site n)-1) (ray (deck (w+count n*k)) t) (ray (deck w) t) := by
  induction k with
  | zero => simp only [Nat.mul_zero,Nat.add_zero];exact fun _ _ => rfl
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact fun i h => (lower n t _ l _ h).trans (ih i h)

theorem repeated (n t w k : Nat) (l : ready n≤t) :
    state n t (w+count (n+1)*k)=state n t w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,show ∀x : Nat,x+count (n+1)=x+count n+count n by
      intro x;rw [double,Nat.add_assoc],flip _ _ _ l,flip _ _ _ l,Bool.not_not,ih]

theorem key (n t w : Nat) (c e : Bool) (h : Nat) (l : ready n≤t) :
    state n t (word n w c e h)=(state n t w ^^ c) ∧
    pulse n t (word n w c e h)=pulse n t w := by
  have g : ∃k : Nat,word n w c e h=place n w c+count (n+1)*k := by
    cases e
    · exact ⟨h+h,by simp only [word,place,Bool.false_eq_true,if_false,
        double (n+1),Nat.add_mul,Nat.mul_add]⟩
    refine ⟨h+h+1,?_⟩
    simp only [word,place,if_true,double (n+1),Nat.add_mul,Nat.mul_add,Nat.mul_one]
    omega
  obtain ⟨k,y⟩ := g
  rw [y,repeated _ _ _ _ l,(slot n t w c l).1]
  refine ⟨rfl,?_⟩
  rw [double, Nat.add_mul,←Nat.add_assoc]
  exact (sameBelow _ _ _ _ l _ (by omega)).trans
    ((sameBelow _ _ _ _ l _ (by omega)).trans (slot n t w c l).2)

theorem following (n t w : Nat) (c e : Bool) (h : Nat) (l : ready (n+1)≤t) :
    state (n+1) t (word n w c e h)=(state (n+1) t (place n w c) ^^ e) ∧
    pulse (n+1) t (word n w c e h)=pulse (n+1) t (place n w c) := by
  rw [word,repeated _ _ _ _ l,(slot (n+1) t _ e l).1]
  refine ⟨rfl,?_⟩
  rw [double (n+1),Nat.add_mul,←Nat.add_assoc]
  exact (sameBelow _ _ _ _ l _ (by omega)).trans
    ((sameBelow _ _ _ _ l _ (by omega)).trans (slot _ _ _ _ l).2)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain
