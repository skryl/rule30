import Rule30.QuickMixerRun

/-!
An absorbing alarm. Site 10 supplies a sample every 108 ticks. The
first true sample sets the register at the next return forever.
The five-cell alarm is quiet at every earlier tick.
-/
namespace Rule30.Quick.Seven.Mixer

def watch (i : Nat) : Op := if i%2=0 then .sample else .emit

theorem period (i : Nat) : watch (i+2)=watch i := by
  simp [watch]

theorem even (i : Nat) : watch (2*i)=.sample := by simp [watch]
theorem odd (i : Nat) : watch (2*i+1)=.emit := by
  rw [watch,if_neg (by omega)]

def input (z : Row) (k : Nat) := run z (49+108*k) 10
def flag (z : Row) (k : Nat) := run z (30+108*k) 7
def Heard (z : Row) (k : Nat) := flag z 0=true ∨ ∃ j, j≤k ∧ input z j=true

theorem flag_eq (z : Row) (k : Nat) : flag z k=value z (2*k) := by
  unfold flag value epoch
  rw [show 30+54*(2*k)=30+108*k by omega]

theorem input_eq (z : Row) (k : Nat) : input z k=fresh z (2*k) := by
  unfold input fresh epoch
  rw [show 30+54*(2*k)+19=49+108*k by omega]

variable {z : Row}

theorem Execution.absorb (h : Execution watch z) (k : Nat) :
    flag z (k+1)=(flag z k || input z k) := by
  rw [flag_eq,flag_eq,input_eq,show 2*(k+1)=2*k+1+1 by omega,h.update,odd,h.update,even]
  simp [Op.update,Sampler.nor]

theorem Execution.heard (h : Execution watch z) (k : Nat) :
    flag z (k+1)=true ↔ Heard z k := by
  induction k with
  | zero => simp [h.absorb,Heard]
  | succ k ih =>
    rw [h.absorb,Bool.or_eq_true,ih,Heard,Heard]
    constructor
    · rintro ((a|⟨j,l,b⟩)|b)
      · exact Or.inl a
      · exact Or.inr ⟨j,by omega,b⟩
      · exact Or.inr ⟨k+1,by omega,b⟩
    rintro (a|⟨j,l,b⟩)
    · exact Or.inl (Or.inl a)
    by_cases e : j=k+1
    · exact Or.inr (e ▸ b)
    exact Or.inl (Or.inr ⟨j,by omega,b⟩)

theorem Execution.alarm (h : Execution watch z) (t : Nat) :
    (mark false).fires (run z t) ↔ ∃ k, t=101+108*k ∧ Heard z k := by
  rw [h.exact]
  constructor
  · rintro ⟨i,g,c,q⟩
    have e : i%2≠0 := by intro a;simp [watch,a] at g
    obtain ⟨k,rfl⟩ : ∃ k, i=2*k+1 := ⟨i/2,by omega⟩
    refine ⟨k,by simp only [epoch,delay,Bool.false_eq_true,↓reduceIte] at q;omega,?_⟩
    rw [←h.heard,flag_eq,show 2*(k+1)=2*k+1+1 by omega,h.update,odd,c]
    rfl
  rintro ⟨k,rfl,y⟩
  refine ⟨2*k+1,odd k,?_,by unfold epoch;rw [show delay false=17 by rfl];omega⟩
  rw [←h.heard,flag_eq,show 2*(k+1)=2*k+1+1 by omega,h.update,odd] at y
  simpa [Op.update] using y

theorem Execution.quiet (h : Execution watch z) :
    (∀ t, ¬ (mark false).fires (run z t)) ↔
      flag z 0=false ∧ ∀ k, input z k=false := by
  constructor
  · intro s
    have n (k : Nat) : ¬Heard z k :=
      fun a => s _ ((h.alarm _).mpr ⟨k,rfl,a⟩)
    exact ⟨Bool.eq_false_iff.mpr (fun b => n 0 (Or.inl b)),
      fun k => Bool.eq_false_iff.mpr (fun b => n k (Or.inr ⟨k,by omega,b⟩))⟩
  rintro ⟨a,b⟩ t
  rw [h.alarm]
  simp [Heard,a,b]

theorem Execution.first (h : Execution watch z) (a : flag z 0=false)
    {k : Nat} (b : input z k=true) (q : ∀ j, j<k → input z j=false) (t : Nat) :
    (mark false).fires (run z t) ↔ ∃ i, k≤i ∧ t=101+108*i := by
  rw [h.alarm]
  constructor
  · rintro ⟨i,e,w|⟨j,l,c⟩⟩
    · simp [a] at w
    have : ¬j<k := by intro p;rw [q j p] at c;contradiction
    exact ⟨i,by omega,e⟩
  rintro ⟨i,l,e⟩
  exact ⟨i,e,Or.inr ⟨k,l,b⟩⟩

end Rule30.Quick.Seven.Mixer
