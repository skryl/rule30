import Rule30.DoubleRelayCarryCore

/-!
One extra Boolean in the signed source. A simultaneous zero is
remembered for one command. When the bit is set, add two to the
ordinary B result, turning a decrement into an increment.
-/
namespace Rule30.Double.Relay.Carry

structure Config where
  reg : State
  memory : Bool
  deriving DecidableEq, Repr

def command (q : Config) : Config :=
  ⟨(Relay.command q.reg).shift q.memory.toNat 0,decide (q.reg.b=0 ∧ q.reg.c=0)⟩

def done (q : Config) := q.reg.b=0 ∧ q.reg.c<0

variable (a : Bool)

def state (i : Int) : Config :=
  if i≤2 then ⟨Pair.state a i,decide (i=2) && !a⟩
  else ⟨(Pair.state a i).shift (!a).toNat (if i=3 then 0 else -↑(!a).toNat),false⟩

theorem early (n : Nat) :
    state a (-32*n)=⟨⟨0,30*(n:Int),16*(n:Int)+1+a.toNat⟩,false⟩ := by
  rw [state,if_pos (by omega),Pair.early,decide_eq_false (by omega),Bool.false_and]

theorem at_zero : state a 0=⟨Pair.initial a,false⟩ := by cases a <;> decide
theorem at_one : state a 1=⟨Pair.middle a true,false⟩ := by cases a <;> decide
theorem at_two : state a 2=⟨Pair.finish a true a,!a⟩ := by cases a <;> decide
theorem at_three : state a 3=⟨third a a,false⟩ := by cases a <;> decide
theorem at_four : state a 4=⟨fourth a a true,false⟩ := by cases a <;> decide

theorem past (i : Int) (hi : i<0) :
    0<(state a i).reg.b ∧ 0<(state a i).reg.c := by
  rw [state,if_pos (by omega)]
  exact Pair.past _ _ hi

private theorem later (i : Int) (hi : 4≤i) :
    (Pair.state a i).b≤ -3 ∧ (Pair.state a i).c<0 := by
  obtain ⟨n,rfl⟩ : ∃ n : Nat, i=4+n := ⟨(i-4).toNat,by omega⟩
  clear hi
  induction n with
  | zero => cases a <;> decide
  | succ n ih =>
    rw [show (4:Int)+↑(n+1:Nat)=4+↑n+1 by omega,Pair.step]
    simp only [Relay.command,State.next]
    split <;> omega

theorem future (i : Int) (hi : 4≤i) :
    (state a i).reg.b<0 ∧ (state a i).reg.c<0 := by
  have e := later a i hi
  rw [state,if_neg (by omega),if_neg (by omega)]
  simp only [State.shift]
  cases a <;> simp <;> omega

private theorem normal {x : State} (b : x.b≠0) : Relay.command x=Mask.step unmasked x := by
  simp [Relay.command,Mask.step,debit,unmasked,b]

theorem step (i : Int) : state a (i+1)=command (state a i) := by
  by_cases p : i<0
  · have b : (Pair.state a i).b≠0 := by have := Pair.past a i p;omega
    rw [state,state,if_pos (by omega),if_pos (by omega),Pair.step]
    simp [command,State.shift,b,show i+1≠2 by omega,show i≠2 by omega]
  by_cases f : 4≤i
  · have b : (state a i).reg.b≠0 := by have := future a i f;omega
    have g : (Pair.state a i).b≠0 := by have := later a i f;omega
    rw [command,normal b,decide_eq_false (by omega),state,state,if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega),Pair.step,normal g,Mask.shift_step]
    simp [State.shift]
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl|rfl <;>
    cases a <;> decide

theorem steps (i : Int) (n : Nat) :
    state a (i+n)=iterateSource command (state a i) n := by
  induction n generalizing i with
  | zero => simp [iterateSource]
  | succ n ih =>
    rw [iterateSource,← step,← ih,show i+↑(n+1:Nat)=i+1+↑n by omega]

theorem return_date (i : Int) : done (state a i) ↔ a=false ∧ i=3 := by
  by_cases p : i<0
  · have h := past a i p
    rw [done]
    omega
  by_cases f : 4≤i
  · have h := future a i f
    rw [done]
    omega
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl|rfl <;>
    cases a <;> unfold done <;> decide

theorem memory (i : Int) : (state a i).memory=true ↔ a=false ∧ i=2 := by
  rw [state];split <;> simp [and_comm] <;> omega

/-- The high controller uses the same phase and B parity throughout.
Its C parity needs a known polarity change for the unit input before
date 0 and again after the fourth debit. -/
theorem compared (i : Int) :
    (state a i).reg.a=(Relay.state true i).a ∧
    (state a i).reg.p=(Relay.state true i).p ∧
    (i<0 ∨ 4≤i → (state a i).reg.q=((Relay.state true i).q ^^ !a)) ∧
    (i=2 ∨ i=3 → (state a i).reg.q=(Relay.state true i).q) := by
  obtain ⟨p,q,r,s⟩ := Pair.compared a i
  by_cases pre : i≤2
  · rw [state,if_pos pre]
    refine ⟨p,?_,fun h => r (by omega),fun h => ?_⟩
    · simp [State.p,q]
    exact congrArg State.q (s (by omega))
  rw [state,if_neg pre]
  refine ⟨p,?_,fun h => ?_,fun h => ?_⟩
  · simp only [State.p,State.shift,q]
    rw [show ((Relay.state true i).b+2*↑(!a).toNat)%2=(Relay.state true i).b%2 by omega]
  · rw [if_neg (by omega),s (by omega)]
    simp only [State.q,State.shift]
    cases a <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
  rw [if_pos (by omega),s (by omega)]
  simp [State.q,State.shift]

end Rule30.Double.Relay.Carry
