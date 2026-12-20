import Rule30.Basic

/-!
A moving prefix with one extra boundary fact.
If the next two bits have nonzero OR, a high at the last known
site makes the next unknown site zero after a Rule 30 tick.
The finite checker needs no restriction on the rest of the orbit.
-/
namespace Rule30.LampStop.Quint.Wake
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

structure Band where
  size : Nat
  data : Nat
  armed : Bool

def Known (x : Row) (j : Int) (n w : Nat) : Prop :=
  ∀ i : Nat, i<n → x (j+i)=w.testBit i

def Fits (x : Row) (j : Int) (a : Band) : Prop :=
  Known x j a.size a.data ∧
    (a.armed=true → (x (j+a.size) || x (j+a.size+1))=true)

def evolve (w : Nat) := w ^^^ ((w >>> 1) ||| (w >>> 2))

def tick (b : Band) : Band :=
  let m := b.size-2
  if b.size<2 then ⟨0,0,false⟩
  else if b.data.testBit (m+1) then
    ⟨m+1+b.armed.toNat,evolve b.data % 2^(m+1),false⟩
  else
    ⟨m,evolve b.data % 2^m,b.data.testBit m || b.armed⟩

def roll (b : Band) : Nat → Band
  | 0 => b
  | t+1 => roll (tick b) t

variable {x : Row} {j : Int} {b : Band} {n w : Nat}

private theorem inner (h : Known x j n w) {i : Nat} (l : i+2<n) :
    step x (j+1+i)=(evolve w).testBit i := by
  simp only [evolve,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,step,localRule]
  rw [show j+1+↑i-1=j+↑i by omega,show j+1+↑i+1=j+↑(2+i:Nat) by omega,
    show j+1+↑i=j+↑(1+i:Nat) by omega,h i (by omega),h (1+i) (by omega),h (2+i) (by omega)]

theorem advance (h : Fits x j b) : Fits (step x) (j+1) (tick b) := by
  by_cases small : b.size<2
  · simp [tick,small,Fits,Known]
  let m := b.size-2
  have n : b.size=m+2 := by unfold m;omega
  have a : x (j+m)=b.data.testBit m := h.1 _ (by omega)
  have c : x (j+m+1)=b.data.testBit (m+1) := by
    rw [show j+↑m+1=j+↑(m+1:Nat) by omega];exact h.1 _ (by omega)
  have e : b.armed=true → (x (j+m+2) || x (j+m+3))=true := by
    rw [show j+↑m+2=j+↑b.size by omega,show j+↑m+3=j+↑b.size+1 by omega]
    exact h.2
  unfold tick
  rw [if_neg small]
  change Fits _ _ (if b.data.testBit (m+1) then _ else _)
  by_cases z : b.data.testBit (m+1)=true
  · rw [if_pos z]
    refine ⟨?_,by simp⟩
    intro i hi
    change i<m+1+b.armed.toNat at hi
    change _ = (evolve b.data % 2^(m+1)).testBit i
    rw [Nat.testBit_mod_two_pow]
    by_cases l : i<m
    · rw [decide_eq_true (by omega),Bool.true_and];exact inner h.1 (by omega)
    by_cases u : i=m
    · subst i
      rw [decide_eq_true (by omega),Bool.true_and,evolve,Nat.testBit_xor,Nat.testBit_or,
        Nat.testBit_shiftRight,Nat.add_comm 1,z,step,localRule,show j+1+↑m=j+↑m+1 by omega,
        show j+↑m+1-1=j+↑m by omega,c,a]
      simp [z]
    have r : b.armed=true := by cases ha : b.armed <;> simp [ha] at hi ⊢ <;> omega
    rw [show i=m+1 by cases ha : b.armed <;> simp [ha] at hi <;> omega,
      decide_eq_false (by omega),Bool.false_and,step,localRule,
      show j+1+↑(m+1:Nat)=j+↑m+2 by omega,show j+↑m+2-1=j+↑m+1 by omega,
      show j+↑m+2+1=j+↑m+3 by omega,c,z,e r]
    rfl
  rw [if_neg z]
  constructor
  · intro i hi
    change i<m at hi
    change _ = (evolve b.data % 2^m).testBit i
    rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and];exact inner h.1 (by omega)
  intro q
  change (b.data.testBit m || b.armed)=true at q
  change (step x (j+1+m) || step x (j+1+m+1))=true
  rw [show j+1+↑m=j+↑m+1 by omega,show j+↑m+1+1=j+↑m+2 by omega,
    step,step,localRule,localRule,show j+↑m+1-1=j+↑m by omega,
    show j+↑m+1+1=j+↑m+2 by omega,show j+↑m+2-1=j+↑m+1 by omega,
    show j+↑m+2+1=j+↑m+3 by omega,c,a,Bool.eq_false_iff.mpr z]
  cases u : x (j+m+2)
  · rw [u] at e
    simp only [Bool.false_or,Bool.xor_false,Bool.false_xor]
    exact Bool.or_eq_true _ _ ▸ (Bool.or_eq_true _ _ ▸ q : _ ∨ _).imp_right e
  · simp

theorem follow (h : Fits x j b) (t : Nat) :
    Fits (run x t) (j+t) (roll b t) := by
  induction t generalizing x j b with
  | zero => simpa [roll,run]
  | succ t ih =>
    rw [roll,Nat.add_comm t,run_add,
      show j+↑(1+t:Nat)=j+1+↑t by omega]
    exact ih (advance h)

def accepts (b : Band) (n w : Nat) : Bool :=
  decide (n≤b.size) && b.data%2^n==w%2^n

theorem recover (h : Fits x j b) {t : Nat} (p : accepts (roll b t) n w=true) :
    Known (run x t) (j+t) n w := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at p
  intro i hi
  have a := congrArg (fun u : Nat => u.testBit i) p.2
  simp only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] at a
  exact ((follow h t).1 i (by omega)).trans a

end Rule30.LampStop.Quint.Wake
