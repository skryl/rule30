import Rule30.DoubleRelayCore

/-!
A single instruction law uses the ordinary unmasked parity debit
outside B=0. On the B=0 plateau it subtracts one exactly when C is
nonzero. The two trajectories enter this plateau at phase zero
with C=0 or 2. They merge two instructions later.
-/
namespace Rule30.Double.Relay

def unmasked : Mask.Table := fun _ => false

def debit (q : State) := if q.b=0 then decide (q.c≠0) else q.p

def command (q : State) : State :=
  {q.next with c:=q.c-(debit q).toNat}

def exitState : State := ⟨14,-1,0⟩

def state (a : Bool) (i : Int) :=
  if i≤0 then Mask.atTime unmasked (initial a) i
  else if i=1 then middle a a
  else Mask.atTime unmasked exitState (i-2)

variable (a : Bool)

@[simp] theorem at_zero : state a 0=initial a := by simp [state]
@[simp] theorem at_one : state a 1=middle a a := rfl
@[simp] theorem at_two : state a 2=exitState := rfl

private theorem monotone (q : State) (i j : Int) (h : i≤j) :
    (Mask.atTime unmasked q j).b≤(Mask.atTime unmasked q i).b ∧
    (Mask.atTime unmasked q j).c≤(Mask.atTime unmasked q i).c := by
  obtain ⟨n,rfl⟩ : ∃ n : Nat, j=i+n := ⟨(j-i).toNat,by omega⟩
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    have e := Mask.step_bounds unmasked (Mask.atTime unmasked q (i+n))
    rw [show i+↑(n+1:Nat)=i+n+1 by omega,Mask.atTime_succ]
    omega

theorem positive (i : Int) (hi : i<0) :
    0<(state a i).b ∧ 0<(state a i).c := by
  have p : 0<(Mask.atTime unmasked (initial a) (-1)).b ∧
      0<(Mask.atTime unmasked (initial a) (-1)).c := by
    rw [show (-1:Int)=0-1 by decide,Mask.atTime_pred,Mask.atTime_zero]
    cases a <;> decide
  have e := monotone (initial a) i (-1) (by omega)
  rw [state,if_pos (by omega)]
  omega

theorem negative (i : Int) (hi : 2<i) :
    (state a i).b<0 ∧ (state a i).c<0 := by
  have e := monotone exitState 1 (i-2) (by omega)
  have p : (Mask.atTime unmasked exitState 1).b<0 ∧
      (Mask.atTime unmasked exitState 1).c<0 := by decide
  rw [state,if_neg (by omega),if_neg (by omega)]
  omega

theorem active (i : Int) : (state a i).b=0 ↔ i=0 ∨ i=1 := by
  by_cases pre : i<0
  · have := positive a i pre;omega
  by_cases post : 2<i
  · have := negative a i post;omega
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl <;> simp [initial,middle,exitState]

private theorem off {q : State} (h : q.b≠0) : command q=Mask.step unmasked q := by
  simp [command,Mask.step,debit,h,unmasked]

theorem advance_state (i : Int) : state a (i+1)=command (state a i) := by
  by_cases pre : i<0
  · rw [off (by have := positive a i pre;omega),state,state,
        if_pos (by omega),if_pos (by omega),Mask.atTime_succ]
  by_cases post : 2≤i
  · rw [off (by rw [ne_eq,active];omega),state,state,
        if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
        show i+1-2=i-2+1 by omega,Mask.atTime_succ]
  rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> cases a <;> decide

theorem steps (i : Int) (n : Nat) :
    state a (i+n)=iterateSource command (state a i) n := by
  induction n generalizing i with
  | zero => simp [iterateSource]
  | succ n ih =>
    rw [iterateSource,← advance_state,← ih,show i+↑(n+1:Nat)=i+1+↑n by omega]

/-- Arbitrarily large initial counter values for both branches. -/
theorem early (n : Nat) :
    state a (-32*n)=⟨0,30*(n:Int),16*(n:Int)+2*a.toNat⟩ := by
  rw [state,if_pos (by omega),show -32*(n:Int)=32*(-↑n) by omega,Mask.atTime_block]
  simp only [initial]
  congr 1 <;> omega

/-- The same phase and same B parity give opposite debits on the
true trajectory at dates 0 and 32. Even that one trajectory cannot
be implemented by a fixed 16-bit mask. -/
theorem not_masked (m : Mask.Table) :
    Mask.step m (state true 0) ≠ state true 1 ∨
    Mask.step m (state true 32) ≠ state true 33 := by
  have later : state true 32=⟨0,-30,-16⟩ := by decide +kernel
  by_cases e : m 0=true
  · right
    rw [show (33:Int)=32+1 by decide,advance_state,later]
    intro h
    have f := congrArg State.c h
    simp [Mask.step,command,debit,State.p,e] at f
  left
  intro h
  have f := congrArg State.c h
  simp [Mask.step,initial,middle,State.p,e] at f

/-- During the two special commands C is on a separate physical
wire. The high port stores even parity in that slot. -/
def upper (q : State) := if q.b=0 then {q with c:=0} else q

def port (q : State) := Mask.code unmasked (upper q)

theorem port_step (i : Int) :
    power 64 (port (state a i))=port (state a (i+1)) := by
  by_cases boundary : i= -1 ∨ i=0 ∨ i=1
  · rcases boundary with rfl | rfl | rfl
    · rw [state,if_pos (by decide),show (-1:Int)=0-1 by decide,
          Mask.atTime_pred,Mask.atTime_zero,show (0:Int)-1+1=0 by decide,at_zero]
      cases a <;> decide +kernel
    · cases a <;> decide +kernel
    cases a <;> decide +kernel
  have l : (state a i).b≠0 := by rw [ne_eq,active];omega
  have h : (state a (i+1)).b≠0 := by rw [ne_eq,active];omega
  rw [port,port,upper,upper,if_neg l,if_neg h,power_sweep,Mask.code_step,
    (off l).symm,advance_state]

end Rule30.Double.Relay
