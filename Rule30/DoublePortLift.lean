import Rule30.DoublePortMaskState

/-!
Translate a masked state to the base table, keeping A and B and
requiring exact equality of C at the next visit to A=0, B even.
This translation respects all steps. It need not preserve zero
of C away from that visit.
-/
namespace Rule30.Double.Mask

private def distance (a : Fin 16) (p : Bool) :=
  a.val + if p ^^ a.val.testBit 0 then 16 else 0

private theorem count (m : Table) (s : State) :
    distance (step m s).a (step m s).p=
      if distance s.a s.p=0 then 31 else distance s.a s.p-1 := by
  rw [p_step]
  exact (show ∀ (a : Fin 16) (p : Bool),
    distance (State.down a) (p ^^ decide (a≠0))=
      if distance a p=0 then 31 else distance a p-1 by decide +kernel) s.a s.p

private def reset (m : Table) (s : State) :=
  (iterateSource (step m) s (distance s.a s.p)).c

private theorem reset_step (m : Table) (s : State) :
    reset m (step m s)=reset m s-(if distance s.a s.p=0 then 16 else 0) := by
  unfold reset
  rw [count]
  cases e : distance s.a s.p with
  | zero =>
    have t := step32 m s
    rw [iterateSource] at t
    rw [if_pos rfl,t]
    rfl
  | succ n => simp only [Nat.succ_ne_zero,if_false,Int.sub_zero]; rfl

private theorem reset_shift (m : Table) (s : State) (i j : Int) :
    reset m (s.shift i j)=reset m s+j := by
  have p : (s.shift i j).p=s.p := by
    simp only [State.p,State.shift,show (s.b+2*i)%2=s.b%2 by omega]
  rw [reset,p,shift_run]
  rfl

def offset (m : Table) (s : State) := reset m s-reset base s
def lift (m : Table) (s : State) : State := ⟨s.a,s.b,s.c+offset m s⟩

theorem offset_shift (m : Table) (s : State) (i j : Int) :
    offset m (s.shift i j)=offset m s := by
  rw [offset,reset_shift,reset_shift,offset]
  omega

theorem lift_shift (m : Table) (s : State) (i j : Int) :
    lift m (s.shift i j)=(lift m s).shift i j := by
  rw [lift,offset_shift,lift]
  simp only [State.shift]
  congr 1 <;> omega

private theorem reset_lift (m : Table) (s : State) :
    reset base (lift m s)=reset m s := by
  have e : lift m s=s.shift 0 (offset m s) := by simp [lift,State.shift]
  rw [e,reset_shift,offset]
  omega

private theorem reset_inj {s r : State} (a : s.a=r.a) (b : s.b=r.b)
    (h : reset base s=reset base r) : s=r := by
  have e : s=r.shift 0 (s.c-r.c) := by
    simp [State.shift,← a,← b,show r.c+(s.c-r.c)=s.c by omega]
  have z := reset_shift base r 0 (s.c-r.c)
  rw [← e,h] at z
  rw [e,show s.c-r.c=0 by omega]
  simp [State.shift]

theorem lift_step (m : Table) (s : State) :
    lift m (step m s)=(lift m s).next := by
  refine reset_inj rfl rfl ?_
  rw [reset_lift,reset_step,← step_base,reset_step,reset_lift]
  rfl

theorem lift_code (m : Table) (s : State) : (lift m s).code=code m s := by
  generalize e : distance s.a s.p=n
  induction n generalizing s with
  | zero =>
    obtain ⟨a,b⟩ := (show ∀ (a : Fin 16) (p : Bool), distance a p=0 →
      a=0 ∧ p=false by decide +kernel) s.a s.p e
    have l : lift m s=s := by simp [lift,offset,reset,e,iterateSource]
    rw [l,State.code,code,port,adjust]
    simp only [State.port,a,b,show bias m 0=false by simp [bias];rfl]
    simp
  | succ n ih =>
    apply power_inj (n:=64)
    rw [power_sweep,power_sweep,State.step,code_step,← lift_step]
    apply ih
    rw [count,e]
    simp

theorem lift_base (s : State) : lift base s=s := by simp [lift,offset]

end Rule30.Double.Mask
