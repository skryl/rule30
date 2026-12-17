import Rule30.TrackLyricWestProbeFerryCM

/-! Retarded binary carry. Only the first two input carries need
to be distinguished locally. The third and later ones saturate a
two-bit field. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
set_option Elab.async false
set_option maxHeartbeats 1550000
set_option maxRecDepth 1500

def carry (j : Nat) : Nat → Bool
  | 0 => false
  | t+1 => decide (2^j ∣ t+1)
def sat (n : Nat) : Fin 4 := ⟨min n 3,by omega⟩

structure Chip where
  tap : Bool
  digit : Bool
  output : Bool
  count : Fin 4

def through (b : Bool) : Chip := ⟨false,false,b,0⟩
def plus (c : Chip) (incoming : Bool) : Chip :=
  ⟨true,c.digit != incoming,c.digit && incoming,sat (c.count.val+incoming.toNat)⟩
def gate (c : Chip) (incoming marker : Bool) : Chip :=
  if c.tap || (incoming && marker) then plus c incoming else through incoming
def counter (j t : Nat) : Chip :=
  ⟨true,t.testBit j,carry (j+1) t,sat (t/2^j)⟩

variable {j t : Nat}

theorem rising (j t : Nat) : (t+1)/2^j=t/2^j+(carry j (t+1)).toNat := by
  rw [Nat.succ_div,carry]
  split
  next e => rw [decide_eq_true e];rfl
  next e => rw [decide_eq_false e];rfl

theorem multiple (j t : Nat) : carry j t=true ↔ 0<t ∧ 2^j ∣ t := by
  cases t <;> simp [carry]

theorem bits (j t : Nat) :
    (t+1).testBit j=(t.testBit j != carry j (t+1)) := by
  rw [Nat.testBit_to_div_mod,Nat.testBit_to_div_mod,rising]
  cases carry j (t+1) <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

theorem spill (j t : Nat) :
    carry (j+1) (t+1)=(t.testBit j && carry j (t+1)) := by
  have g := rising (j+1) t
  rw [Nat.pow_succ,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,rising j] at g
  rw [Nat.testBit_to_div_mod]
  cases a : carry j (t+1) <;> cases b : carry (j+1) (t+1) <;>
    simp [a,b] at g ⊢ <;> omega

theorem countUp (j t : Nat) :
    plus (counter j t) (carry j (t+1))=counter j (t+1) := by
  rw [plus,counter,counter,bits,spill,rising]
  dsimp only
  congr 1
  apply Fin.ext
  simp only [sat]
  omega

theorem earlier (h : t<2^j) : carry j t=false := by
  apply Bool.eq_false_iff.mpr
  intro g
  obtain ⟨p,l⟩ := (multiple ..).mp g
  exact Nat.not_le_of_gt h (Nat.le_of_dvd p l)

theorem start (j : Nat) : carry j (2^j)=true :=
  (multiple ..).mpr ⟨Nat.two_pow_pos _,Nat.dvd_refl _⟩

theorem between {y : Nat} (l : 2^j<y) (m : y<2*2^j) : carry j y=false := by
  apply Bool.eq_false_iff.mpr
  intro g
  obtain ⟨_,k,e⟩ := (multiple ..).mp g
  rcases k with _|_|k
  · rw [Nat.mul_zero] at e;omega
  · rw [Nat.mul_one] at e;omega
  rw [Nat.mul_succ,Nat.mul_succ] at e
  omega

theorem before (h : t<2^j) :
    counter j t=⟨true,false,false,0⟩ := by
  rw [counter,Nat.testBit_lt_two_pow h,earlier (by rw [Nat.pow_succ];omega),
    Nat.div_eq_of_lt h]
  rfl

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
