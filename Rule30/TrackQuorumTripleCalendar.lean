import Rule30.TrackQuorumCalendar

/-! A quadratic change of observation dates. Three addresses per
logical strobe copy the same physical bit after phase-preserving
delays. All other times will sample the eastern blank. -/
namespace Rule30.TrackQuorum.Triple
open Rotor.Front.Pair.Compass
open Queue (panel)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def P (p : CTS.Program) := (panel p).P
def scale (p : CTS.Program) := if P p%3=1 then 4*P p else 8*P p
def stage (t : Nat) := (t+1).log2/2
def width (p : CTS.Program) (t : Nat) := scale p*4^stage t
def base (p : CTS.Program) (t : Nat) := 9*(t+1)*width p t
def stop (p : CTS.Program) (t : Nat) := 9*(t+2)*width p t

/-- The address decoder uses a word-length operation and shifts. -/
def index (p : CTS.Program) (u : Nat) :=
  let k := (u/(9*scale p)).log2/4
  u/(9*scale p*4^k)-1

theorem positive (p : CTS.Program) : 0<P p := (panel p).e.positive (panel p).i

theorem parity (p : CTS.Program) : P p%3=1 ∨ P p%3=2 := by
  have h : P p=2^(((Queue.data p).length+2-3)+1+4) := by
    change HeadBoundary.power ((Queue.data p).length+2)*2^4=_
    rw [HeadBoundary.power,Nat.mul_comm 2,←Nat.pow_succ,←Nat.pow_add]
  rw [h]
  exact Fast.odd _

theorem factor (p : CTS.Program) :
    P p ∣ scale p ∧ 4*P p≤scale p ∧ scale p≤8*P p ∧ scale p%3=1 := by
  have h := parity p
  unfold scale
  split
  · exact ⟨Nat.dvd_mul_left _ _,by omega,by omega,by omega⟩
  exact ⟨Nat.dvd_mul_left _ _,by omega,by omega,by omega⟩

theorem limits (t : Nat) : 4^stage t≤t+1 ∧ t+1<4*4^stage t := by
  have a : 4^stage t=2^(2*stage t) := (Nat.pow_mul 2 2 _).symm
  rw [a]
  constructor
  · exact (Nat.le_log2 (by omega)).mp (by unfold stage;omega)
  rw [show 4*2^(2*stage t)=2^(2+2*stage t) by rw [Nat.pow_add]]
  exact (Nat.log2_lt (by omega)).mp (by unfold stage;omega)

theorem wide (p : CTS.Program) (t : Nat) :
    P p*t<width p t ∧ width p t%3=1 ∧ width p t≤8*P p*(t+1) := by
  obtain ⟨_,a,b,c⟩ := factor p
  obtain ⟨u,v⟩ := limits t
  have l := Nat.mul_le_mul_right (4^stage t) a
  rw [Nat.mul_comm 4 (P p),Nat.mul_assoc] at l
  refine ⟨Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (positive p)) l,
    ?_,Nat.mul_le_mul b u⟩
  rw [width,Nat.mul_mod,c,TrackPairRead.Serial.one]

theorem ordered (p : CTS.Program) (t : Nat) : stop p t≤base p (t+1) := by
  have l : (t+1).log2≤(t+1+1).log2 :=
    (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (show stage t≤stage (t+1) by unfold stage;omega)))

theorem band (p : CTS.Program) (t : Nat) :
    stop p t=base p t+9*width p t ∧ base p t%3=0 := by
  constructor
  · rw [stop,base,Nat.mul_succ 9 (t+1),Nat.add_mul]
  rw [base,Nat.mul_assoc,Nat.mul_mod]
  simp

theorem cost (p : CTS.Program) (t : Nat) :
    stop p t≤72*P p*(t+1)*(t+2) := by
  have h := Nat.mul_le_mul_left (9*(t+2)) (wide p t).2.2
  rw [Nat.mul_comm 9, Nat.mul_assoc (t+2) 9 (8*P p*(t+1)),←Nat.mul_assoc 9,
    ←Nat.mul_assoc 9 8,Nat.mul_comm (t+2) ((9*8*P p)*(t+1)),Nat.mul_comm (t+2) 9] at h
  exact h

theorem decode {p : CTS.Program} {u t : Nat} (a : base p t≤u) (b : u<stop p t) :
    index p u=t := by
  have m : 0<9*scale p := by have := (factor p).2.1;have := positive p;omega
  have n : 0<9*width p t := by have := (wide p t).1;omega
  have low := (Nat.le_div_iff_mul_le n).mpr (show (t+1)*(9*width p t)≤u by
    rw [←Nat.mul_assoc,Nat.mul_comm (t+1)];exact a)
  have high := (Nat.div_lt_iff_lt_mul n).mpr (show u<(t+2)*(9*width p t) by
    rw [←Nat.mul_assoc,Nat.mul_comm (t+2)];exact b)
  have e : 2^(4*stage t)=4^stage t*4^stage t := by
    rw [show 4*stage t=2*stage t+2*stage t by omega,Nat.pow_add,Nat.pow_mul]
  obtain ⟨x,y⟩ := limits t
  have d : 9*width p t=4^stage t*(9*scale p) := by
    rw [width,←Nat.mul_assoc,Nat.mul_comm]
  have l : 2^(4*stage t)≤u/(9*scale p) := by
    apply (Nat.le_div_iff_mul_le m).mpr
    rw [e,Nat.mul_assoc,←d]
    exact (Nat.le_div_iff_mul_le n).mp (Nat.le_trans x low)
  have h : u/(9*scale p)<2^(4*stage t+3) := by
    apply (Nat.div_lt_iff_lt_mul m).mpr
    rw [Nat.pow_add,e,Nat.mul_comm _ (2^3),←Nat.mul_assoc 8,Nat.mul_assoc _ (4^stage t),←d]
    exact (Nat.div_lt_iff_lt_mul n).mp (by omega)
  have pos := Nat.two_pow_pos (4*stage t)
  have g := (Nat.le_log2 (by omega)).mpr l
  have r := (Nat.log2_lt (by omega)).mpr h
  have k : (u/(9*scale p)).log2/4=stage t := by omega
  unfold index
  dsimp only
  rw [k,Nat.mul_assoc 9]
  unfold width at low high
  omega

end Rule30.TrackQuorum.Triple
