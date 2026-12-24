import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailLeg

/-! Some parity of tap addresses occurs at unbounded rank. This
is an existence argument for an infinite subsequence. For any
given compatible pair the observation times have finite searches. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail

private theorem residue (f : Nat → Nat) :
    ∃b : Nat,∀s : Nat,∃m : Nat,s<m ∧ f m%2=b := by
  by_cases h : ∀s : Nat,∃m : Nat,s<m ∧ f m%2=0
  · exact ⟨0,h⟩
  obtain ⟨t,g⟩ := Classical.not_forall.mp h
  refine ⟨1,?_⟩
  intro s
  have e : f (s+t+1)%2≠0 := fun v => g ⟨s+t+1,by omega,v⟩
  exact ⟨s+t+1,by omega,by omega⟩

def ladder (x : Row) (t : Nat) (f : Nat → Nat) :=
  ∀m : Nat,m≤f m ∧ compatible x t (f m) (f (m+1)) ∧
    m<distance x t (f m) (f (m+1))

def dates (x : Row) (t s : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => max s (fromTime x t (f 0))
  | m+1 => arrival x t (f m) (f (m+1)) (dates x t s f m)

def tower (x : Row) (t s : Nat) :=
  ∃f : Nat → Nat,ladder x t f ∧
    ∀m : Nat,s+m≤dates x t s f m ∧
      Leg x t (f m) (f (m+1)) (dates x t s f m) ∧
      dates x t s f (m+1)=arrival x t (f m) (f (m+1)) (dates x t s f m)

variable {x : Row} {t n : Nat} {w : Nat → Bool} {q : Bool}

theorem grades (h : installed x t n w q) : ∃f : Nat → Nat,ladder x t f := by
  obtain ⟨b,e⟩ := residue (dest x t)
  let next (s : Nat) := Classical.choose (e s)
  have g (s : Nat) : s<next s ∧ dest x t (next s)%2=b := Classical.choose_spec (e s)
  let f (m : Nat) := Nat.rec (motive:=fun _ => Nat) (next 0)
    (fun j r => next (dest x t r+2*j+3)) m
  have a (r : Nat) : r≤dest x t r := by
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih => exact Nat.le_trans (Nat.succ_le_succ ih) (deeper h _)
  have p (m : Nat) : m≤f m ∧ dest x t (f m)%2=b := by
    induction m with
    | zero => exact ⟨Nat.zero_le _,(g 0).2⟩
    | succ m ih =>
      have c : dest x t (f m)+2*m+3<f (m+1) ∧ dest x t (f (m+1))%2=b :=
        g (dest x t (f m)+2*m+3)
      exact ⟨by omega,c.2⟩
  refine ⟨f,?_⟩
  intro m
  have y : dest x t (f m)+2*m+3<f (m+1) := (g _).1
  have l := a (f m)
  have v := a (f (m+1))
  refine ⟨(p m).1,⟨by omega,(p m).2.trans (p (m+1)).2.symm⟩,?_⟩
  unfold distance
  omega

theorem linked (h : installed x t n w q) (s : Nat) : tower x t s := by
  obtain ⟨f,l⟩ := grades h
  have a (m : Nat) : s+m≤dates x t s f m ∧ fromTime x t (f m)≤dates x t s f m := by
    induction m with
    | zero => exact ⟨Nat.le_max_left _ _,Nat.le_max_right _ _⟩
    | succ m ih =>
      have g := (carry h (l m).2.1 ih.2).after
      exact ⟨Nat.le_trans (Nat.succ_le_succ ih.1) g.1,g.2⟩
  exact ⟨f,l,fun m => ⟨(a m).1,carry h (l m).2.1 (a m).2,rfl⟩⟩

theorem counts (a b d s : Nat) :
    tower (compare a b d 0 Relay.empty) (Bridge.route (clockPort a b) d).time s :=
  linked (compared a b d 0 Relay.empty) s

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail
