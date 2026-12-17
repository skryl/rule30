import Rule30.TrackLyricWestProbeRipple

/-! The carry line builds its own dyadic taps. The next new tap
is born exactly when an ordinary carry crosses the slow mirror.
No preassigned infinite array of positions is required. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 1500

def site : Nat → Nat
  | 0 => 0
  | i+1 => 2^i
def current (i t : Nat) : Chip :=
  if i=0 ∨ 2^i≤t then counter i t else through false

/-- At physical tick x+t. -/
def row : Nat → Nat → Chip
  | 0,t => counter 0 t
  | _+1,0 => through false
  | x+1,t+1 => gate (row (x+1) t) (row x (t+1)).output
      (Relay.mirror (x+1) (x+1+(t+1)))

def array (T x : Nat) : Chip :=
  if x≤T then row x (T-x) else through false

variable {t x i : Nat}

theorem growing (i : Nat) : site i<site (i+1) := by
  cases i with
  | zero => decide
  | succ i => rw [site,site,Nat.pow_succ];have := Nat.two_pow_pos i;omega

theorem awake (i t : Nat) : (current i t).output=carry (i+1) t := by
  rw [current]
  split
  · rfl
  next h => rw [earlier (by rw [Nat.pow_succ];omega)];rfl

theorem newTap (x i : Nat) (e : x+1=site (i+1))
    (a : ∀t,(row x t).output=carry (i+1) t) (t : Nat) :
    row (x+1) t=current (i+1) t := by
  rw [site] at e
  induction t with
  | zero =>
    rw [row,current,if_neg (by have := Nat.two_pow_pos (i+1);omega)]
  | succ t ih =>
    rw [row,ih,a]
    by_cases l : 2^(i+1)≤t
    · rw [current,if_pos (.inr l),current,if_pos (.inr (by omega)),gate,if_pos (by rfl),countUp]
    rw [current,if_neg (by omega)]
    by_cases h : 2^(i+1)=t+1
    · have y : Relay.mirror (x+1) (x+1+(t+1))=true := by
        apply (Relay.slow ..).mpr
        rw [Nat.pow_succ] at h
        omega
      rw [y,current,if_pos (.inr (by omega)),←countUp,before (by omega),←h,start,gate]
      rfl
    rw [current,if_neg (by omega),earlier (by omega),gate]
    rfl

theorem wire (x i : Nat) (u : x+1<2^(i+1))
    (a : ∀t,(row x t).output=carry (i+2) t) (t : Nat) :
    row (x+1) t=through (carry (i+2) t) := by
  induction t with
  | zero => rw [row,carry]
  | succ t ih =>
    rw [row,ih,a,gate]
    have b : ¬(carry (i+2) (t+1) && Relay.mirror (x+1) (x+1+(t+1)))=true := by
      intro e
      obtain ⟨g,h⟩ := (Bool.and_eq_true ..).mp e
      have := (Relay.slow ..).mp h
      have k : t+1<2^(i+2) := by rw [Nat.pow_succ];omega
      rw [earlier k] at g;contradiction
    exact if_neg b

theorem bank (i x : Nat) (l : site i≤x) (u : x<site (i+1)) (t : Nat) :
    row x t=if x=site i then current i t else through (carry (i+1) t) := by
  induction i generalizing x t with
  | zero =>
    have e : x=0 := by rw [site,Nat.pow_zero] at u;omega
    rw [e,row,if_pos (by rfl),current,if_pos (.inl rfl)]
  | succ i ih =>
    have g := growing i
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : site (i+1)≠0)
    have a (t : Nat) : (row n t).output=carry (i+1) t := by
      rw [ih n (by omega) (by omega)]
      split
      · exact awake _ _
      rfl
    induction l generalizing t with
    | refl => rw [if_pos rfl,e];exact newTap n i e.symm a t
    | @step x l k =>
      change site (i+1)≤x at l
      rw [if_neg (by omega)]
      apply wire x i (by rw [site] at u;exact u)
      intro s
      rw [k (by omega)]
      split
      · exact awake _ _
      rfl

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
