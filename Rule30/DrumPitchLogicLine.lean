import Rule30.DrumPitchLogicPeriod

/-! One assisted line. Copy every data lamp, even the zeros, to the
front input of a later slot. The address is affine in the global
five-block group number. The line does no label or phase testing. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Selector
open Penta
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 5000000

abbrev Stream := Nat → Row × Bool

def start (f : Stream) (j : Nat) := Cord.set (f j).1 (f j).2
def data (f : Stream) (j k : Nat) := Tern.lamp (start f j) (5*k+4)
def alarm (f : Stream) (j k : Nat) := Tern.lamp (start f j) (5*k+2)

def play (p : Plan) (n N : Nat) (pos : 0<N) (initial : Nat → Bool) (i : Nat) : Row × Bool :=
  let x := if i=0 then seed p n else
    let a := play p n N pos initial (i-1)
    Tern.frame (Cord.set a.1 a.2) (span n)
  let b := if i<N then initial i else
    let k := i-N
    let a := play p n N pos initial (k/(n+6))
    Tern.lamp (Cord.set a.1 a.2) (5*(k%(n+6))+4)
  (x,b)
termination_by i
decreasing_by
  · omega
  have := Nat.div_le_self (i-N) (n+6)
  omega

structure Line (p : Plan) (n N : Nat) (initial : Nat → Bool) (f : Stream) : Prop where
  seed : (f 0).1=Selector.seed p n
  prefixBits : ∀i,i<N → (f i).2=initial i
  advance : ∀j,(f (j+1)).1=Tern.frame (start f j) (span n)
  copy : ∀j k,k<n+6 → (f (N+(n+6)*j+k)).2=data f j k

theorem actual (p : Plan) (n N : Nat) (pos : 0<N) (initial : Nat → Bool) :
    Line p n N initial (play p n N pos initial) := by
  constructor
  · rw [play,if_pos rfl]
  · intro i l
    rw [play,if_pos l]
  · intro j
    rw [play,if_neg (Nat.succ_ne_zero j)]
    simp only [Nat.add_sub_cancel,start]
  intro j k l
  rw [play,if_neg (by omega : ¬N+(n+6)*j+k<N)]
  dsimp only
  rw [Nat.add_assoc,Nat.add_sub_cancel_left,Nat.mul_add_mod,Nat.mod_eq_of_lt l,
    Nat.mul_add_div (Nat.zero_lt_of_lt l),Nat.div_eq_of_lt l,Nat.add_zero]
  rfl

def phase (p : Plan) (f : Stream) : Nat → Bool
  | 0 => false
  | j+1 => xor (phase p f j) ((f j).2 && (p j).toggle)

variable {p : Plan} {n N : Nat} {initial : Nat → Bool} {f : Stream}

theorem Line.armed (h : Line p n N initial f) (j : Nat) :
    Armed p n j (f j).1 (phase p f j) := by
  induction j with
  | zero => rw [h.seed,phase]; exact boot p n
  | succ j ih =>
    rw [h.advance,phase]
    exact ih.next _

theorem Line.lamps (h : Line p n N initial f) (j k : Nat) (l : k<n+6) :
    let u := Duplex.mk (f j).2 (phase p f j)
    alarm f j k=(decide (k=0) && report (p j).alert u) ∧
    data f j k=test u (sampleAt (p j).choose n k) :=
  (h.armed j).read _ k l

theorem Line.contact (h : Line p n N initial f) (j : Nat) :
    (f j).1 (-1)=false ∧ (f j).1 2=phase p f j ∧
    start f j (-1)=(f j).2 ∧ (∀i,i≠ -1 → start f j i=(f j).1 i) :=
  ⟨(h.armed j).pins.1,(h.armed j).pins.2,rfl,Cord.replace _ _⟩

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Selector
