import Rule30.DoubleRelaySteerCore

/-!
At B=0 move C one unit towards zero. Else use the standard B parity
debit. Keep the Carry instruction on B and on the stored test bit.
-/
namespace Rule30.Double.Relay.Steer
open Carry (Config)

def offset (q : Config) (c : Int) : Config := ⟨q.reg.shift 0 c,q.memory⟩

def command (q : Config) :=
  offset (Carry.command q) (if q.reg.b=0 ∧ q.reg.c<0 then 2 else 0)

def done (q : Config) := q.reg.a=12 ∧ q.reg.c=0

theorem zero (q : Config) : offset q 0=q := by simp [offset,State.shift]

theorem nonzero {q : Config} (h : q.reg.b≠0) (n : Int) :
    command (offset q n)=offset (Carry.command q) n := by
  simp [offset,command,Carry.command,Relay.command,debit,State.shift,State.p,State.next,h]
  omega

variable (a : Bool)

def state (i : Int) := offset (Carry.state a i) (if 4≤i then 2*↑(!a).toNat else 0)

theorem prior (i : Int) (h : i<4) : state a i=Carry.state a i := by
  rw [state,if_neg (by omega),zero]

theorem early (n : Nat) :
    state a (-32*n)=⟨⟨0,30*(n:Int),16*(n:Int)+1+a.toNat⟩,false⟩ := by
  rw [prior a _ (by omega),Carry.early]

theorem at_four : state a 4=⟨target (plain a),false⟩ := by cases a <;> decide

theorem step (i : Int) : state a (i+1)=command (state a i) := by
  by_cases p : i<3
  · have e : ¬((Carry.state a i).reg.b=0 ∧ (Carry.state a i).reg.c<0) := by
      change ¬Carry.done _
      rw [Carry.return_date];omega
    rw [prior a _ (by omega),prior a _ (by omega),Carry.step,command,if_neg e,zero]
  by_cases k : i=3
  · subst i;cases a <;> decide
  have h := Carry.future a i (by omega)
  rw [state,state,if_pos (by omega),if_pos (by omega),nonzero (by omega),Carry.step]

theorem steps (i : Int) (n : Nat) :
    state a (i+n)=iterateSource command (state a i) n := by
  induction n generalizing i with
  | zero => simp [iterateSource]
  | succ n ih =>
    rw [iterateSource,← step,← ih,show i+↑(n+1:Nat)=i+1+↑n by omega]

theorem past (i : Int) (hi : i<0) :
    0<(state a i).reg.b ∧ 0<(state a i).reg.c := by
  rw [prior a _ (by omega)]
  exact Carry.past a i hi

theorem future (i : Int) (hi : 5≤i) :
    (state a i).reg.b<0 ∧ (state a i).reg.c<0 := by
  obtain ⟨n,rfl⟩ : ∃ n : Nat, i=5+n := ⟨(i-5).toNat,by omega⟩
  clear hi
  induction n with
  | zero => cases a <;> decide
  | succ n ih =>
    have b : (state a (5+n+1)).reg.b<0 := by
      have e := Carry.future a (5+n+1) (by omega)
      simpa [state,offset,State.shift] using e.1
    rw [show (5:Int)+↑(n+1:Nat)=5+↑n+1 by omega]
    refine ⟨b,?_⟩
    rw [step,command,if_neg (by omega),zero]
    simp only [Carry.command,Relay.command,State.shift]
    omega

theorem completion (i : Int) : done (state a i) ↔ a=false ∧ i=4 := by
  by_cases p : i<0
  · have h := past a i p
    rw [done];omega
  by_cases f : 5≤i
  · have h := future a i f
    rw [done];omega
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega with rfl|rfl|rfl|rfl|rfl <;>
    cases a <;> unfold done <;> decide

theorem compared (i : Int) :
    (state a i).reg.a=(Relay.state true i).a ∧
    (state a i).reg.p=(Relay.state true i).p ∧
    (i<0 ∨ 4≤i → (state a i).reg.q=((Relay.state true i).q ^^ !a)) := by
  obtain ⟨p,q,r,_⟩ := Carry.compared a i
  refine ⟨p,by simpa [state,offset,State.p,State.shift] using q,fun h => ?_⟩
  rw [← r h]
  simp only [state,offset,State.q,State.shift]
  split <;> congr 2 <;> omega

end Rule30.Double.Relay.Steer
