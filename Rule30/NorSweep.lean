import Rule30.Counter
import Rule30.Pulse

/-!
An increasing family of NOR sweeps on a single Rule 30 orbit.
A counter tap has a zero on its left. After its first high phase,
the site on its right stays high. The following site receives the
inverted tap, and the next one updates by NOR. Write and read gates
on two taps of the same parity can meet the same right-moving address.
-/
namespace Rule30.NorSweep
open Carrier Counter Clock Pulse

def nor (c a : Bool) := !(c || a)

/-- A safe time for the high marker and the command supplied by the tap. -/
def warm (i : Nat) := ready i + 2^i + 2

theorem warm_mono {i j : Nat} (h : i ≤ j) : warm i ≤ warm j := by
  have := ready_mono h
  have d : 2^i ≤ 2^j := Nat.pow_le_pow_right (by decide) h
  unfold warm
  omega

private theorem sticky {i t : Nat} (ht : ready i ≤ t) :
    ray one (t+1) (tap i+1) = (ray one t (tap i) || ray one t (tap i+1)) := by
  rw [Carrier.advance,show (tap i:Int)+1-2 = tap i-1 by omega,Int.add_sub_cancel,
    (clock i).guard ht]
  simp [localRule]

theorem marker (i t : Nat) (ht : ready i + 2^i + 1 ≤ t) :
    ray one t (tap i+1) = true := by
  have positive := Nat.two_pow_pos i
  have high : ∃ s, ready i ≤ s ∧ s ≤ ready i + 2^i ∧ ray one s (tap i) = true := by
    cases h : ray one (ready i) (tap i) with
    | true => exact ⟨_,Nat.le_refl _,by omega,h⟩
    | false =>
      exact ⟨ready i+2^i,by omega,Nat.le_refl _,by rw [(clock i).flip (ready i) (Nat.le_refl _),h];rfl⟩
  obtain ⟨s,lo,hi,on⟩ := high
  have hold (k : Nat) : ray one (s+1+k) (tap i+1) = true := by
    induction k with
    | zero => simp [sticky lo,on]
    | succ k ih =>
      rw [← Nat.add_assoc,sticky (i:=i) (t:=s+1+k) (by omega),ih];simp
  simpa [show s+1+(t-(s+1)) = t by omega] using hold (t-(s+1))

theorem inverted (i t : Nat) (ht : ready i + 2^i + 1 ≤ t) :
    ray one (t+1) (tap i+2) = !ray one t (tap i) := by
  rw [Carrier.advance,Int.add_sub_cancel,show (tap i:Int)+2-1=tap i+1 by omega,marker i _ ht]
  simp [localRule]

/-- The aligned tick on sweep i. Raising s by one advances to the
next address, two sites lower in the frame moving right. -/
def visit (i s : Nat) := s + tap i / 2 + 1

def address (parity s : Nat) : Int := parity - 2*(s:Int)

def command (i s : Nat) := ray one (visit i s) (tap i+2)
def value (i s : Nat) := ray one (visit i s) (tap i+3)

theorem address_eq (i s : Nat) :
    address (tap i % 2) s = (tap i:Int)+2-2*(visit i s:Int) := by
  unfold address visit
  omega

theorem later {i j : Nat} (h : i < j) (par : tap i%2 = tap j%2) (s : Nat) :
    visit i s < visit j s := by
  have := increasing h
  unfold visit
  omega

private theorem align (t : Nat) (j : Int) :
    cell one t j = ray one t (j+2*(t:Int)) := by
  unfold cell ray
  rw [show j+2*(t:Int)-t = j+t by omega]

/-- A gate at a fixed right-moving address. The two inputs are raw
neighboring cells. The first site carries the marker 1. -/
structure Gate (x : Row) (j : Int) (c a : Bool) : Prop where
  high : x (j-1) = true
  op : x j = c
  data : x (j+1) = a

theorem Gate.result {x : Row} {j : Int} {c a : Bool} (g : Gate x j c a) :
    cell x 1 (j-1) = nor c a := by
  rw [tick,Pulse.start,Pulse.start,Pulse.start,Int.sub_add_cancel,show j-1+2=j+1 by omega,
    g.high,g.op,g.data]
  simp [nor]

theorem gate {i s : Nat} (h : warm i ≤ s) :
    Gate (cell one (visit i s)) (address (tap i%2) s) (command i s) (value i s) := by
  have ht : ready i + 2^i + 1 ≤ visit i s := by unfold warm at h; unfold visit;omega
  rw [address_eq]
  constructor
  · rw [align, show (tap i:Int)+2-2*↑(visit i s)-1+2*↑(visit i s) = tap i+1 by omega]
    exact marker _ _ ht
  · rw [align,Int.sub_add_cancel];rfl
  · rw [align, show (tap i:Int)+2-2*↑(visit i s)+1+2*↑(visit i s) = tap i+3 by omega]
    rfl

theorem command_eq {i s : Nat} (h : warm i ≤ s) :
    command i s = !ray one (s+tap i/2) (tap i) := by
  unfold command visit
  exact inverted _ _ (by unfold warm at h;omega)

/-- In laboratory coordinates the counter bit writes its complement
one site right. The NOR result appears at the command site one tick
later. The result is the operand of the next gate on this sweep. -/
theorem transfer {i s : Nat} (h : warm i ≤ s) :
    value i (s+1) = nor (command i s) (value i s) := by
  have ht : ready i + 2^i + 1 ≤ visit i s := by unfold warm at h; unfold visit;omega
  unfold value command
  rw [show visit i (s+1) = visit i s + 1 by unfold visit;omega,Carrier.advance,
    show (tap i:Int)+3-2=tap i+1 by omega,show (tap i:Int)+3-1=tap i+2 by omega,
    marker _ _ ht]
  simp [localRule,nor]

theorem physical {i s : Nat} (h : warm i ≤ s) :
    let t := s + tap i/2
    let j := (tap i:Int)-t
    run one t j = !command i s ∧
    run one (t+1) (j+1) = command i s ∧
    run one (t+1) (j+2) = value i s ∧
    run one (t+2) (j+1) = nor (command i s) (value i s) := by
  intro t j
  refine ⟨?_,?_,?_,?_⟩
  · rw [command_eq h,Bool.not_not];rfl
  · unfold command visit ray
    rw [show (tap i:Int)+2-↑(s+tap i/2+1:Nat) = j+1 by unfold j t;omega]
  · unfold value visit ray
    rw [show (tap i:Int)+3-↑(s+tap i/2+1:Nat) = j+2 by unfold j t;omega]
  · rw [← transfer h]
    unfold value visit ray
    rw [show s+1+tap i/2+1=t+2 by unfold t;omega,
      show (tap i:Int)+3-↑(t+2:Nat) = j+1 by unfold j t;omega]

theorem flip_command {i s : Nat} (h : warm i ≤ s) :
    command i (s+2^i) = !command i s := by
  have pos := Nat.two_pow_pos i
  rw [command_eq (i:=i) (s:=s+2^i) (by omega),command_eq h,
    show s+2^i+tap i/2 = s+tap i/2+2^i by omega,
    (clock i).flip _ (by unfold warm ready at h;omega)]

theorem keep_command {i j s : Nat} (lt : i < j) (ht : warm j ≤ s) :
    command i (s+2^j) = command i s := by
  have pos := Nat.two_pow_pos j
  have h := Nat.le_trans (warm_mono (Nat.le_of_lt lt)) ht
  rw [command_eq (i:=i) (s:=s+2^j) (by omega),command_eq h,
    show s+2^j+tap i/2 = s+tap i/2+2^j by omega,
    ← read_eq, ← read_eq, preserve lt (by unfold warm at ht;omega)]

theorem keep_value {i j s : Nat} (lt : i+4 ≤ j) (ht : warm j ≤ s) :
    value i (s+2^j) = value i s := by
  have pos := Nat.two_pow_pos j
  have h1 := increasing (show i < i+1 by omega)
  have h2 := increasing (show i+1 < i+2 by omega)
  have h3 := increasing (show i+2 < i+3 by omega)
  have h4 := increasing (show i+3 < j by omega)
  unfold value
  rw [show visit i (s+2^j) = visit i s + 2^j by unfold visit;omega]
  apply (clock j).prior.later
  · unfold warm ready at ht
    unfold visit
    omega
  omega

end Rule30.NorSweep
