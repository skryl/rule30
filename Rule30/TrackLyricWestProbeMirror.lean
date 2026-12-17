import Rule30.TrackLyricWestProbeEchoes

/-! A generator of dyadic return pulses made from finite signals.
A one-tick wave reflects from a pulse delayed by three ticks per
link. At the origin each return starts the next trip. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

def mirror : Nat → Nat → Bool
  | 0,t => decide (t=0)
  | j+1,t => decide (3≤t) && mirror j (t-3)
def wave : Nat → Nat → Pair
  | 0,_ => blank
  | t+1,0 => (decide (t=1) || (wave t 1).2,false)
  | t+1,j+1 =>
    let m := mirror (j+1) (t+1)
    let x := (wave t j).1
    let y := (wave t (j+2)).2
    (x && !m,y || (x && m))

def east (j t : Nat) := ∃n : Nat,j<2^n ∧ t=2*2^n+j
def west (j t : Nat) := ∃n : Nat,0<j ∧ j≤2^n ∧ t+j=4*2^n

theorem slow (j t : Nat) : mirror j t=true ↔ t=3*j := by
  induction j generalizing t with
  | zero => simp [mirror]
  | succ j ih =>
    rw [mirror,Bool.and_eq_true,decide_eq_true_eq,ih]
    omega

theorem start (t : Nat) : east 0 (t+1) ↔ t=1 ∨ west 1 t := by
  constructor
  · rintro ⟨_|n,l,e⟩
    · rw [Nat.pow_zero] at e;omega
    rw [Nat.pow_succ] at e
    exact .inr ⟨n,by decide,Nat.two_pow_pos n,by omega⟩
  rintro (rfl|⟨n,_,l,e⟩)
  · exact ⟨0,by decide,by decide⟩
  exact ⟨n+1,Nat.two_pow_pos _,by rw [Nat.pow_succ];omega⟩

theorem onward (j t : Nat) :
    east (j+1) (t+1) ↔ east j t ∧ t+1≠3*(j+1) := by
  constructor
  · rintro ⟨n,l,e⟩
    exact ⟨⟨n,by omega,by omega⟩,by omega⟩
  rintro ⟨⟨n,l,e⟩,m⟩
  exact ⟨n,by omega,by omega⟩

theorem turn (j t : Nat) :
    west (j+1) (t+1) ↔ west (j+2) t ∨ (east j t ∧ t+1=3*(j+1)) := by
  constructor
  · rintro ⟨n,_,l,e⟩
    by_cases h : j+1=2^n
    · exact .inr ⟨⟨n,by omega,by omega⟩,by omega⟩
    exact .inl ⟨n,by omega,by omega,by omega⟩
  rintro (⟨n,_,l,e⟩|⟨⟨n,l,e⟩,g⟩) <;> exact ⟨n,by omega,by omega,by omega⟩

theorem travel (t j : Nat) :
    ((wave t j).1=true ↔ east j t) ∧ ((wave t j).2=true ↔ west j t) := by
  induction t generalizing j with
  | zero =>
    have a : ¬east j 0 := by rintro ⟨n,l,e⟩;omega
    have b : ¬west j 0 := by rintro ⟨n,l,s,e⟩;omega
    simp [wave,blank,a,b]
  | succ t ih =>
    cases j with
    | zero =>
      have b : ¬west 0 (t+1) := by rintro ⟨n,l,s,e⟩;omega
      simp [wave,start,(ih 1).2,b]
    | succ j =>
      have r : mirror (j+1) (t+1)=false ↔ t+1≠3*(j+1) := by
        rw [Bool.eq_false_iff,Ne,slow]
      simp only [wave,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,
        (ih j).1,(ih (j+2)).2,onward,turn,r,slow,and_self]

theorem returns (t : Nat) : (wave t 0).1=true ↔ ∃n : Nat,t=2^(n+1) := by
  rw [(travel t 0).1,east]
  constructor
  · rintro ⟨n,_,e⟩;exact ⟨n,by rw [e,Nat.add_zero,Nat.pow_succ']⟩
  rintro ⟨n,rfl⟩
  exact ⟨n,Nat.two_pow_pos _,by rw [Nat.pow_succ',Nat.add_zero]⟩

end Rule30.TrackLyric.West.Probe.Sync.Relay
