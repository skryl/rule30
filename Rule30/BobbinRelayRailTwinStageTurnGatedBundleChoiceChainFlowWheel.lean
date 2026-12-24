import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowScreen

/-! A single repeated preset gives a clock of d+1 steps. Its periodic background depends on d alone. The front input can be any natural number. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def constant (d : Nat) : Program := fun _ => d

theorem wheel (d j r : Nat) :
    state (constant d) j r=Divide.rear d j r ∧ earned (constant d) j r=zeros d j r := by
  induction r with
  | zero => exact ⟨rfl,rfl⟩
  | succ r ih =>
    rw [state,earned,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem wheelLaw (d r : Nat) :
    state (constant d) 0 r+r=(d+1)*earned (constant d) 0 r ∧ state (constant d) 0 r≤d := by
  rw [(wheel d 0 r).1,(wheel d 0 r).2]
  have h := Divide.balance d 0 r
  simpa using h

theorem tailAt (u : Program) (j r : Nat) :
    drop (film u j) (distance u r)=film (after u r) (state u j r) := by
  induction r with
  | zero =>
    funext z
    rw [distance,drop,Nat.zero_add];rfl
  | succ r ih =>
    have a (x : Tape) (l m : Nat) : drop x (l+m)=drop (drop x l) m := by
      funext z;unfold drop;rw [Nat.add_assoc]
    have t : after u r 0=u r := by simp [after]
    have b : next (after u r)=after u (r+1) := by
      funext k;unfold next after;congr 1;omega
    rw [distance,a,ih,splitFilm,t,b,state]
    funext z
    rw [drop,emit,Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left]

def period (d : Nat) := size d*(d+1)

theorem motion (d r : Nat) :
    elapsed (constant d) r=15*rate d*r ∧ distance (constant d) r=size d*r := by
  induction r with
  | zero => simp [elapsed,distance]
  | succ r ih =>
    rw [elapsed,distance,ih.1,ih.2,Nat.mul_succ,Nat.mul_succ]
    exact ⟨rfl,rfl⟩

theorem reset (d : Nat) : state (constant d) 0 (d+1)=0 := by
  have v : state (constant d) 0 1=d := by simp [state,reload,constant]
  have t := untilZero (constant d) 0 1 d (by omega)
  rw [Nat.add_comm 1 d] at t
  omega

theorem periodic (d z : Nat) :
    film (constant d) 0 (period d+z)=film (constant d) 0 z := by
  have t := tailAt (constant d) 0 (d+1)
  rw [(motion _ _).2,reset] at t
  exact congrFun t z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
