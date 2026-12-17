import Rule30.TrackLyricWestProbeLanes

/-! A staggered pilot takes two ticks then three ticks on alternating
links. Its coincidence with the final packet marks two thirds of the
frame length. Three independent Boolean wires return to the origin. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

def pilot : Nat → Nat → Bool
  | 0,t => decide (t=0)
  | j+1,t => let d := 2+j%2
             decide (d≤t) && pilot j (t-d)
def reference (j t : Nat) := decide (j%2=0) && pilot j t

inductive Wire
  | occupied
  | anchor
  | done

def sense (a : Wire) (current previous : Packet) (marker : Bool) :=
  match current with
  | none => false
  | some d => d.last && match a with
    | .occupied => decide (d.pair≠blank)
    | .anchor => marker
    | .done => previous.isNone
def localBit (a : Wire) (f : Nat → Pair) (D j t : Nat) :=
  sense a (lane f D j t) (lane f D j (t-1)) (reference j t)
def echo (g : Nat → Nat → Bool) (j : Nat) : Nat → Bool
  | 0 => g j 0
  | t+1 => g j (t+1) || echo g (j+1) t
def port (a : Wire) (f : Nat → Pair) (D t : Nat) := echo (localBit a f D) 0 t

def flag (a : Wire) (f : Nat → Pair) (D j : Nat) : Prop :=
  match a with
  | .occupied => record f (D-1) j≠blank
  | .anchor => 3*j=2*D
  | .done => j+1=D

variable {f : Nat → Pair} {D j t : Nat} {a : Wire}

theorem transit (j t : Nat) : pilot j t=true ↔ 2*t+j%2=5*j := by
  induction j generalizing t with
  | zero => simp [pilot];omega
  | succ j ih =>
    rw [pilot,Bool.and_eq_true,decide_eq_true_eq,ih]
    omega

theorem calibrated (j D : Nat) : reference j (D+j)=true ↔ 3*j=2*D := by
  rw [reference,Bool.and_eq_true,decide_eq_true_eq,transit]
  omega

theorem contact (a : Wire) (f : Nat → Pair) (D j t : Nat) :
    localBit a f D j t=true ↔ j<D ∧ t=D+j ∧ flag a f D j := by
  have q : localBit a f D j t=true → j<D ∧ t=D+j := by
    unfold localBit sense
    cases e : lane f D j t with
    | none => simp
    | some d =>
      intro h
      have y := timing _ e
      exact ⟨y.1,y.2.2.mp (Bool.and_eq_true _ _ |>.mp h).1⟩
  by_cases b : j<D ∧ t=D+j
  · obtain ⟨l,rfl⟩ := b
    rw [localBit,lastWord f l]
    cases a with
    | occupied => simp [sense,flag,l]
    | anchor => simp [sense,flag,l,calibrated]
    | done => simp [sense,flag,l,firstLast f l]
  exact iff_of_false (fun h => b (q h)) (fun h => b ⟨h.1,h.2.1⟩)

theorem reflect (g : Nat → Nat → Bool) (j t : Nat) :
    echo g j t=true ↔ ∃d r,t=r+d ∧ g (j+d) r=true := by
  induction t generalizing j with
  | zero =>
    rw [echo]
    constructor
    · intro h;exact ⟨0,0,rfl,h⟩
    rintro ⟨d,r,e,h⟩
    obtain rfl : d=0 := by omega
    obtain rfl : r=0 := by omega
    exact h
  | succ t ih =>
    rw [echo,Bool.or_eq_true,ih]
    constructor
    · rintro (h|⟨d,r,e,h⟩)
      · exact ⟨0,t+1,rfl,h⟩
      exact ⟨d+1,r,by omega,by rw [show j+(d+1)=j+1+d by omega];exact h⟩
    rintro ⟨_|d,r,e,h⟩
    · exact .inl (by rw [e];exact h)
    exact .inr ⟨d,r,by omega,by rw [show j+1+d=j+(d+1) by omega];exact h⟩

theorem received (a : Wire) (f : Nat → Pair) (D t : Nat) :
    port a f D t=true ↔ ∃j,j<D ∧ t=D+2*j ∧ flag a f D j := by
  rw [port,reflect]
  simp only [Nat.zero_add,contact]
  constructor
  · rintro ⟨j,r,e,l,g,h⟩
    exact ⟨j,l,by omega,h⟩
  rintro ⟨j,l,e,h⟩
  exact ⟨j,D+j,by omega,l,rfl,h⟩

theorem done (f : Nat → Pair) (p : 0<D) (t : Nat) :
    port .done f D t=true ↔ t=D+2*(D-1) := by
  rw [received]
  simp only [flag]
  constructor
  · rintro ⟨j,l,e,h⟩;omega
  intro h
  exact ⟨D-1,by omega,h,by omega⟩

theorem anchor (f : Nat → Pair) (h : Nat) (t : Nat) :
    port .anchor f (3*2^h) t=true ↔ t=3*2^h+2*(2*2^h) := by
  rw [received]
  simp only [flag]
  constructor
  · rintro ⟨j,l,e,h⟩;omega
  intro e
  have := Nat.two_pow_pos h
  exact ⟨2*2^h,by omega,e,by omega⟩

end Rule30.TrackLyric.West.Probe.Sync.Relay
