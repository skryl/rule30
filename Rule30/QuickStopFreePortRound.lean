import Rule30.QuickStopFreePortTable

/-! The return of the twenty eastern cells and a causal
delay to the five-cell test, with no assumptions about the
right half-line after the seven input cells. -/
namespace Rule30.Quick.Stop.Free.Port

def Primed (x : Row) :=
  (∀ i : Nat,x (-↑i)=(field 0 i).1) ∧ low (move x)%2^21=0x14b51d

def operand (x : Row) := (low (move x) >>> 21)%128
def delay (x : Row) := choose (operand x)

theorem bit (x : Row) {i : Nat} (h : i<7) : (operand x).testBit i=x (21+↑i) := by
  rw [operand,show 128=2^7 by decide,Nat.testBit_mod_two_pow,decide_eq_true h,
    Bool.true_and,Nat.testBit_shiftRight,low_bit _ (by omega),move]
  congr 1;omega

variable {x : Row} {t : Nat}

theorem Primed.armed (a : Primed x) : Armed x := by
  refine ⟨a.1,?_⟩
  have u := low_split x
  rw [show x 0=(field 0 0).1 from a.1 0,show (field 0 0).1=true by decide] at u
  have c := a.2
  simp at u;omega

theorem Primed.wait (a : Primed x) : hit x=false := by
  have c := a.2
  have e : word x=10 := by unfold word;rw [Nat.shiftRight_eq_div_pow];omega
  rw [hit,e]
  decide

theorem cases_delay (x : Row) : delay x=0 ∨ delay x=2 ∨ delay x=3 := by
  unfold delay choose
  split
  · exact Or.inr (Or.inl rfl)
  split
  · exact Or.inr (Or.inr rfl)
  exact Or.inl rfl

private theorem restore (t : Nat) : Decade.pull (rail (t+1)) (field t 1)=rail t := by
  have g (i : Nat) : Decade.pairs (rail (t+1)) (field t 1) i=field t (i+1) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Decade.pairs,ih,backward t (i+1)];rfl
  funext i
  exact congrArg Prod.fst (g i)

private theorem load (a : Primed x) :
    Ready (rail 0) (stage (delay x) 0) (move x) := by
  constructor
  · intro i
    unfold move rail
    rw [show -(i:Int)-1= -↑(i+1:Nat) by omega,a.1]
  have l : operand x<128 := Nat.mod_lt _ (by decide)
  obtain ⟨_,d,j,e⟩ := entrance ⟨_,l⟩
  refine ⟨⟨_,j⟩,?_⟩
  change (stage (delay x) 0).width=28 at d
  rw [d]
  refine Eq.trans ?_ e
  have c := a.2
  change low (move x)%2^28=0x14b51d+2097152*operand x
  rw [operand,Nat.shiftRight_eq_div_pow]
  omega

theorem Primed.stages (a : Primed x) (e : t≤duration (delay x)) :
    Ready (rail t) (stage (delay x) t) (move (run x t)) := by
  induction t with
  | zero => exact load a
  | succ t ih =>
    have v := ih (by omega)
    rw [←restore] at v
    have p := route (delay x) (cases_delay x) ⟨t,e⟩
    have s : move (run x (t+1))=step (move (run x t)) := by
      funext i
      simp only [move,run,step,show i-1+1=i+1-1 by omega]
    rw [s]
    exact v.tick p.1 p.2

theorem Primed.reset (a : Primed x) (e : delay x=0) : Primed (run x 11) := by
  have v := a.stages (t:=11) (by rw [e];decide)
  rw [e] at v
  obtain ⟨j,m⟩ := v.2
  have y : j.val=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
  rw [y] at m
  exact ⟨(a.armed.reset a.wait).1,m⟩

private theorem truncate {z w : Nat} (l : 12≤w) : gate (z%2^w)=gate z := by
  have g : z%2^w%4096=z%4096 :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l)
  unfold gate
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  congr 1;omega

theorem Primed.flight (a : Primed x) (e : delay x≠0) (l : t≤delay x) :
    trial x t=decide (t=delay x) := by
  have d : delay x=2 ∨ delay x=3 :=
    (cases_delay x).resolve_left e
  have v := a.stages (t:=11*t) (by unfold duration;omega)
  obtain ⟨j,m⟩ := v.2
  obtain ⟨g,q⟩ := samples _ d ⟨t,by omega⟩
  change 12≤(stage (delay x) (11*t)).width at g
  have y := q j
  rw [←m,truncate g] at y
  exact y

end Rule30.Quick.Stop.Free.Port
