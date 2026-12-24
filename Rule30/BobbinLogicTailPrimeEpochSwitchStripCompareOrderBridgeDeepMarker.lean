import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeDeepPath

/-! The first simultaneous run of ten zeros at a fixed eastbound
probe marks reception seventeen ticks in advance. The probe never
changes the row. No program parameter is needed to recognize it. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Deep

def zeros (x : Row) (t n : Nat) :=
  ∀i : Nat,i<n → east x t (↑i+1)=false

def quiet (x : Row) (t n : Nat) :=
  ∀i : Nat,i<n → pair (east x (t+i))=(false,false)

theorem stepZeros (x : Row) (t n : Nat) :
    zeros x t (n+2) ↔ pair (east x t)=(false,false) ∧ zeros x (t+1) n := by
  constructor
  · intro h
    refine ⟨Prod.ext (h 0 (by omega)) (h 1 (by omega)),?_⟩
    intro i l
    rw [stepEast,h i (by omega),show (↑i:Int)+1+1=↑(i+1:Nat)+1 by omega,
      show (↑i:Int)+1+2=↑(i+2:Nat)+1 by omega,h (i+1) (by omega),h (i+2) (by omega)]
    rfl
  rintro ⟨a,b⟩
  rw [pair,Prod.mk.injEq] at a
  have g (j : Nat) (l : j≤n) :
      east x t (↑j+1)=false ∧ east x t (↑j+2)=false := by
    induction j with
    | zero => exact a
    | succ j ih =>
      obtain ⟨c,d⟩ := ih (by omega)
      have r := b j (by omega)
      rw [stepEast,c,show (↑j:Int)+1+1=↑j+2 by omega,d,
        show (↑j:Int)+1+2=↑(j+1:Nat)+2 by omega] at r
      rw [show (↑(j+1:Nat):Int)+1=↑j+2 by omega]
      exact ⟨d,by simpa only [localRule,Bool.false_or,Bool.false_xor] using r⟩
  intro i l
  by_cases k : i≤n
  · exact (g i k).1
  rw [show (↑i:Int)+1=↑n+2 by omega]
  exact (g n (by omega)).2

theorem together (x : Row) (t n : Nat) : zeros x t (2*n) ↔ quiet x t n := by
  induction n generalizing t with
  | zero => simp [zeros,quiet]
  | succ n ih =>
    rw [Nat.mul_succ,stepZeros,ih]
    constructor
    · rintro ⟨a,b⟩ i l
      cases i with
      | zero => exact a
      | succ i =>
        rw [show t+(i+1)=t+1+i by omega]
        exact b i (by omega)
    intro h
    refine ⟨h 0 (by omega),?_⟩
    intro i l
    rw [show t+1+i=t+(i+1) by omega]
    exact h (i+1) (by omega)

def marker (x : Row) (t : Nat) :=
  ∀i : Nat,i<10 → Rule30.run x t (↑t+1+↑i)=false

theorem spatial (x : Row) (t : Nat) : marker x t ↔ quiet x t 5 := by
  rw [←together]
  simp only [marker,zeros,site,show (2:Nat)*5=10 by rfl,
    show ∀i : Nat,(↑t:Int)+1+↑i=↑t+(↑i+1) from fun i => by omega]

private theorem broken (u : Int) :
    ¬((wall (u+1),wall (u+2))=(false,false) ∧
      (wall (u+11),wall (u+12))=(false,false) ∧
      (wall (u+21),wall (u+22))=(false,false)) := by
  have g (j : Fin 14) :
      ¬((wall (↑j.val+1),wall (↑j.val+2))=(false,false) ∧
        (wall (↑j.val+11),wall (↑j.val+12))=(false,false) ∧
        (wall (↑j.val+21),wall (↑j.val+22))=(false,false)) := by decide +revert +kernel
  let j : Fin 14 := ⟨(u%14).toNat,by omega⟩
  have e : (j.val:Int)=u%14 := by change ↑(u%14).toNat=u%14;omega
  rw [periodic (u+1) (↑j.val+1) (by omega),periodic (u+2) (↑j.val+2) (by omega),
    periodic (u+11) (↑j.val+11) (by omega),periodic (u+12) (↑j.val+12) (by omega),
    periodic (u+21) (↑j.val+21) (by omega),periodic (u+22) (↑j.val+22) (by omega)]
  exact g j

private theorem mark (j : Fin 5) : trace (88+j.val)=(false,false) := by decide +revert +kernel

private theorem unique (i : Fin 88) : ¬(∀j : Fin 5,trace (i.val+j.val)=(false,false)) :=
  by decide +revert +kernel

theorem first {x : Row} {k : Int} {n : Nat}
    (h : ∀i : Nat,i<n+105 → pair (east x i)=
      if i<n then wallPair k i else trace (i-n)) :
    marker x (n+88) ∧ ∀t : Nat,t<n+88 → ¬marker x t := by
  constructor
  · rw [spatial]
    intro i l
    rw [h _ (by omega),if_neg (by omega),show n+88+i-n=88+i by omega]
    exact mark ⟨i,l⟩
  intro t l
  rw [spatial]
  intro a
  by_cases b : t<n
  · have u := a 0 (by omega)
    have v := a 1 (by omega)
    rw [Nat.add_zero,h _ (by omega),if_pos b,wallPair] at u
    rw [h _ (by omega)] at v
    by_cases e : t+1<n
    · rw [if_pos e,wallPair,
        show (10:Int)*↑(t+1:Nat)-k+1=10*↑t-k+11 by omega,
        show (10:Int)*↑(t+1:Nat)-k+2=10*↑t-k+12 by omega] at v
      have w := a 2 (by omega)
      rw [h _ (by omega)] at w
      by_cases c : t+2<n
      · rw [if_pos c,wallPair,
          show (10:Int)*↑(t+2:Nat)-k+1=10*↑t-k+21 by omega,
          show (10:Int)*↑(t+2:Nat)-k+2=10*↑t-k+22 by omega] at w
        exact broken _ ⟨u,v,w⟩
      rw [if_neg c,show t+2-n=0 by omega] at w
      exact (show trace 0≠(false,false) by decide) w
    rw [if_neg e,show t+1-n=0 by omega] at v
    exact (show trace 0≠(false,false) by decide) v
  apply unique ⟨t-n,by omega⟩
  intro j
  have u := a j.val j.isLt
  rw [h _ (by omega),if_neg (by omega),show t+j.val-n=t-n+j.val by omega] at u
  exact u

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Deep
