import Rule30.TrackLyricWestProbeContrast

/-! An auxiliary nearest-neighbor line reads a marked finite block
of raw pairs. Each lane uses the current upstream packet and one
older packet. The last packet in lane j gives physical depth j.
Nothing is fed back into the observed Rule 30 orbit. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1500

structure Data where
  pair : Pair
  last : Bool
abbrev Packet := Option Data

def source (f : Nat → Pair) (D : Nat) : Nat → Packet
  | 0 => none
  | t+1 => if t<D then some ⟨f t,decide (t+1=D)⟩ else none
def send : Packet → Packet → Packet
  | some a,some b => some ⟨gate a.pair b.pair,a.last⟩
  | _,_ => none
def lane (f : Nat → Pair) (D : Nat) : Nat → Nat → Packet
  | 0,t => source f D t
  | _j+1,0 => none
  | j+1,t+1 => send (lane f D j t) (lane f D j (t-1))

variable {f : Nat → Pair} {D i j t : Nat} {a b : Packet}

theorem zero (f : Nat → Pair) (D j : Nat) : lane f D j 0=none := by
  cases j <;> rfl

theorem both (e : send a b≠none) : a≠none ∧ b≠none := by
  cases a <;> cases b <;> simp_all [send]

theorem aperture (h : lane f D j t≠none) : 2*j+1≤t ∧ t≤D+j := by
  induction j generalizing t with
  | zero =>
    cases t with
    | zero => contradiction
    | succ t =>
      rw [lane,source] at h
      split at h <;> first | contradiction | omega
  | succ j ih =>
    cases t with
    | zero => contradiction
    | succ t =>
      rw [lane] at h
      have g := ih (both h).1
      have u := ih (both h).2
      omega

theorem through (f : Nat → Pair) (e : j≤i) (l : i<D) :
    lane f D j (i+j+1)=some ⟨record f i j,decide (i+1=D)⟩ := by
  induction j generalizing i with
  | zero => rw [Nat.add_zero,lane,source,if_pos l,base]
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [lane,show i+1+(j+1)=i+1+j+1 by omega,ih (by omega) l,
        show i+1+j+1-1=i+j+1 by omega,ih (by omega) (by omega),send,edgeStep _ (by omega)]

theorem lastWord (f : Nat → Pair) (l : j<D) :
    lane f D j (D+j)=some ⟨record f (D-1) j,true⟩ := by
  have y := through f (D:=D) (j:=j) (i:=D-1) (by omega) (by omega)
  rw [show D-1+j+1=D+j by omega,decide_eq_true (by omega)] at y
  exact y

theorem timing (d : Data) (h : lane f D j t=some d) :
    j<D ∧ d.pair=record f (t-j-1) j ∧ (d.last=true ↔ t=D+j) := by
  have g := aperture (show lane f D j t≠none by rw [h];simp)
  have y := through f (D:=D) (j:=j) (i:=t-j-1) (by omega) (by omega)
  rw [show t-j-1+j+1=t by omega,h] at y
  obtain rfl := Option.some.inj y
  refine ⟨by omega,rfl,?_⟩
  simp only [decide_eq_true_eq]
  omega

theorem firstLast (f : Nat → Pair) (l : j<D) :
    lane f D j (D+j-1)=none ↔ j+1=D := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro m
    have a : j+1<D := by omega
    have y := through f (D:=D) (j:=j) (i:=D-2) (by omega) (by omega)
    rw [show D-2+j+1=D+j-1 by omega,h] at y
    contradiction
  intro h
  apply Classical.byContradiction
  intro g
  have := aperture g
  omega

end Rule30.TrackLyric.West.Probe.Sync.Relay
