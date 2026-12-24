import Rule30.CouplerStripeSelectBankVoteRiseResult

/-! The fixed clock for far scans is the previous
stamp plus two low cells. Only positive matches launch a probe.
The dyadic decomposition is for the proof. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Track
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

def Clock (x : Row) (t : Nat) := 0<t ∧
  (Pivot.Stamp (right x t) ∧ right x t (-12)=false) ∧ right x t (-13)=false

def index (n : Nat) := 131072*n

variable {x : Row} {t : Nat}

theorem exactClock (h : Pivot.Enabled x) (t : Nat) :
    Clock x t ↔ ∃n : Nat,0<n ∧ t=index n := by
  constructor
  · rintro ⟨l,a,b⟩
    obtain ⟨n,e⟩ := (Pivot.decides h.state t l).mp a
    rw [e,(Pivot.atAsk h.state n).payload,Depth.bit,Depth.odd,
      Bool.false_xor,Bool.not_eq_false',decide_eq_true_eq] at b
    exact ⟨(n+1)/2,by omega,by unfold index;unfold Pivot.ask at e;omega⟩
  rintro ⟨n,l,e⟩
  have r : 0<t := by unfold index at e;omega
  have v : t=Pivot.ask (2*n-1) := by unfold index at e;unfold Pivot.ask;omega
  refine ⟨r,(Pivot.decides h.state t r).mpr ⟨_,v⟩,?_⟩
  rw [v,(Pivot.atAsk h.state _).payload,Depth.bit,Depth.odd,decide_eq_true (by omega)]
  rfl

theorem factor (n : Nat) (l : 0<n) : ∃m j : Nat,n=2^m*(2*j+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases p : n%2=1
    · exact ⟨0,n/2,by simp;omega⟩
    obtain ⟨m,j,e⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨m+1,j,?_⟩
    rw [Nat.pow_succ,Nat.mul_right_comm,←e]
    omega

theorem pulseEq (m : Nat) : Rise.pulse m=index (2^m) := Pivot.period m

theorem positive (m : Nat) : 0<Rise.pulse m := Depth.positive _

theorem atTime (h : Pivot.Enabled x) (m : Nat) : Clock x (Rise.pulse m) :=
  (exactClock h _).mpr ⟨2^m,Nat.pow_pos (by decide),pulseEq m⟩

theorem classify (h : Pivot.Enabled x) (c : Clock x t) :
    ∃m j : Nat,t=Rise.pulse m*(2*j+1) := by
  obtain ⟨n,l,e⟩ := (exactClock h _).mp c
  obtain ⟨m,j,v⟩ := factor n l
  exact ⟨m,j,by rw [e,v,pulseEq,index,index,Nat.mul_assoc]⟩

theorem first (h : Pivot.Enabled x) (c : Clock x t) : Rise.pulse 0≤t := by
  obtain ⟨n,l,e⟩ := (exactClock h _).mp c
  rw [pulseEq,Nat.pow_zero,e,index,index]
  omega

theorem issue (h : Pivot.Enabled x) (c : Clock x t) :
    ∃k a,8≤k ∧ Flow.Link x t k true a := by
  obtain ⟨n,l,e⟩ := (exactClock h _).mp c
  have v : t=Pivot.ask (2*(n-1)+1) := by unfold index at e;unfold Pivot.ask;omega
  rw [v]
  exact (Pivot.alternate h (n-1)).far

end Rule30.WriteChain.Select.Bank.Vote.Track
