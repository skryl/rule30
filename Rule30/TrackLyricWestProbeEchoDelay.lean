import Rule30.TrackLyricWestProbeEchoVisit

/-! The timing control can obtain H using two small counters at
the origin. Count ticks since the last input packet and save the
count on each occupied echo. The positive report remains the
separate finite color comparison. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay
open Stretch (high)
set_option Elab.async false
set_option maxHeartbeats 1550000
set_option maxRecDepth 1500

def lag (D : Nat) := 2*(D-1)
def age (f : Nat → Pair) (D : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => if finish f D (t+1) then 0 else age f D t+1
def save (f : Nat → Pair) (D : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => if port .occupied f D (t+1) then age f D (t+1) else save f D t
def reading (f : Nat → Pair) (D : Nat) := save f D (D+lag D)/2

variable {f : Nat → Pair} {s D t H : Nat}

theorem limits (f : Nat → Pair) (D t : Nat) : age f D t≤t ∧ save f D t≤t := by
  induction t with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ t ih =>
    have a : age f D (t+1)≤t+1 := by rw [age];split <;> omega
    exact ⟨a,by rw [save];split <;> omega⟩

theorem elapsed (f : Nat → Pair) (l : 0<D) (s : Nat) : age f D (D+s)=s := by
  induction s with
  | zero =>
    cases D with
    | zero => contradiction
    | succ d =>
      rw [Nat.add_zero,age,if_pos ((inputEnd f l _).mpr rfl)]
  | succ s ih =>
    rw [←Nat.add_assoc,age,if_neg (mt (inputEnd f l _).mp (by omega)),ih]

theorem remain (h : port .occupied f D s=true)
    (q : ∀i,port .occupied f D i=true → i≤s) (l : s≤t) (a : 0<s) :
    save f D t=age f D s := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction n with
  | zero =>
    cases s with
    | zero => contradiction
    | succ s => rw [Nat.add_zero,save,if_pos h]
  | succ n ih =>
    have b : port .occupied f D (s+n+1)≠true := fun g =>
      Nat.not_lt_of_ge (q _ g) (by omega)
    rw [←Nat.add_assoc,save,if_neg b,ih]

theorem timed (l : 0<D) (z : 0<H) (y : H=top (record f (D-1)) (D-1)) :
    reading f D=H := by
  obtain ⟨h,a,c⟩ := latest l z y
  rw [reading,lag,remain a c (by omega) (by omega),elapsed f l]
  omega

/-- The block length in the proofs. During the physical wait the
first three-times-power-of-two cue selects this many pairs. -/
def window (q : Nat) := 3*2^(q/3).log2
def feed (f : Nat → Pair) (T D i : Nat) := f (T-D+i+1)
def depthAt (f : Nat → Pair) (T D : Nat) := reading (feed f T D) D
def alarmAt (f : Nat → Pair) (T D : Nat) := test (feed f T D) D (D+lag D)

theorem cue {h q : Nat} (a : fit q h) :
    window q=3*2^h ∧ armed (window q) ∧ window q<q ∧
      ∀i,window q<i → i≤q → ¬armed i := by
  obtain ⟨m,n⟩ := a
  have d : (q/3).log2=h := logarithm _ (by omega) (by omega)
  rw [window,d]
  exact ⟨rfl,trigger h,m,fun _ u l => silence ⟨u,by omega⟩⟩

theorem recordAt (f : Nat → Pair) (T : Nat) (l : 0<D) :
    high (Stretch.rawData f (T-D) D)=top (record (feed f T D) (D-1)) (D-1) := by
  rw [high,show (Stretch.rawData f (T-D) D).length=D by simp [Stretch.rawData],prepare]
  dsimp only
  congr 1
  apply previous
  intro j g
  have u : j<(Stretch.rawData f (T-D) D).length := by simp [Stretch.rawData];omega
  rw [List.getElem?_eq_getElem u,Option.getD_some]
  simp [Stretch.rawData,feed]

end Rule30.TrackLyric.West.Probe.Sync.Relay
