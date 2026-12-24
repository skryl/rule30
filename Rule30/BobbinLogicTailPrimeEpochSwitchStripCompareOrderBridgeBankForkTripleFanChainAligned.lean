import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanChainModes

/-! If the prior receiver bits disagree on a sensitive pair,
shift the link by the sender's half period. The two receiver
bits are exchanged with one complement. Their commands swap
without complement. This gives a sensitive pair with equal
prior bits while keeping the higher inputs independent. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain

def gap (n v w : Nat) := state (n+1) v w ^^ state (n+1) v (w+count n)

def clean (n v w : Nat) := selected n v w && !gap n v w

def available (n v : Nat) : Nat → Bool
  | 0 => false
  | k+1 => available n v k || clean n v k

theorem check (n v k : Nat) :
    available n v k=true ↔ ∃w : Nat,w<k ∧ clean n v w=true := by
  induction k with
  | zero => simp [available]
  | succ k ih =>
    rw [available,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨w,h,e⟩ | e)
      · exact ⟨w,by omega,e⟩
      exact ⟨k,by omega,e⟩
    rintro ⟨w,l,h⟩
    by_cases e : w=k
    · subst w;exact Or.inr h
    exact Or.inl ⟨w,by omega,h⟩

theorem oldInteraction (n v : Nat) :
    total (gap n v) (count n)=full (n+1) v := by
  change total (fun i => state (n+1) v i ^^ state (n+1) v (i+count n)) _=_
  rw [full,double,split,add]

theorem initialGap (n v w : Nat) (a : w<count n)
    (b : full (n+1) v=false) (g : gap n v w=true) : 0<n := by
  cases n with
  | succ n => omega
  | zero =>
    change w<1 at a
    have e := (oldInteraction 0 v).trans b
    change total (gap 0 v) (0+1)=false at e
    rw [total,total,Bool.false_xor] at e
    rw [show w=0 by omega,e] at g
    contradiction

theorem exchange (n v w : Nat) (l : ready (n+1)≤v) :
    gap n (v+width n) w=(!gap n v w) ∧
    selected n (v+width n) w=selected n v w := by
  have s (u : Nat) : state (n+1) (v+width n) u=state (n+1) v (u+count n) := by
    rw [state,state,Trio.bit,Trio.bit,addCount]
  have p (u : Nat) : pulse (n+1) (v+width n) u=pulse (n+1) v (u+count n) := by
    rw [pulse,pulse,source,source,addCount]
  have r : pulse (n+1) v (w+count (n+1))=pulse (n+1) v w :=
    lower (n+1) v w l _ (by omega)
  rw [gap,gap,selected,selected,s,s,p,p,Nat.add_assoc,←double,flip _ _ _ l,r]
  exact (show ∀a b c d : Bool,(b ^^ (!a))=(!(a ^^ b)) ∧ (d ^^ c)=(c ^^ d)
    by decide) _ _ _ _

theorem eighth (n t k : Nat) (l : ready n≤t) : full n (t+8*k)=full n t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show t+8*(k+1)=t+8*k+4+4 by omega,polarity _ _ (by omega),
      polarity _ _ (by omega),Bool.not_not,ih]

theorem eighthDemand (n t k : Nat) (l : ready n≤t) :
    demand n (t+8*k)=demand n t := by
  rw [delta _ _ (by omega),delta _ _ l,eighth _ _ _ l,
    show t+8*k+1=t+1+8*k by omega,eighth _ _ _ (by omega)]

def adjust (n v : Nat) := if available n v (count n) then 0 else width n

theorem aligned (n v : Nat) (l : ready (n+1)≤v)
    (b : full (n+1) v=false) (o : demand (n+1) v=true) :
    adjust n v≤width n ∧ (∃k : Nat,adjust n v=8*k) ∧
    ∃w : Nat,w<count n ∧ clean n (v+adjust n v) w=true := by
  rw [adjust]
  split
  · rename_i a
    exact ⟨Nat.zero_le _,⟨0,rfl⟩,(check _ _ _).mp a⟩
  rename_i a
  obtain ⟨w,r,h⟩ := witness n v o
  have g : gap n v w=true := by
    cases e : gap n v w with
    | true => rfl
    | false =>
      exact False.elim (a ((check _ _ _).mpr ⟨w,r,by rw [clean,h,e];rfl⟩))
  have u := initialGap n v w r b g
  have q : ∃k : Nat,width n=8*k := by
    cases n with
    | zero => omega
    | succ n => exact ⟨count n,by rw [size,double];omega⟩
  obtain ⟨e,f⟩ := exchange n v w l
  refine ⟨Nat.le_refl _,q,w,r,?_⟩
  rw [clean,e,f,g,h]
  rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain
