import Rule30.TrackFlagGuard
import Rule30.DoubleRelayBobbinTrackInputCost

/-! A fixed universal program starts with all data in its first counter.
The length of its literal Track word determines this counter exactly. -/
namespace Rule30.TrackFlag.Fixed
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

def counted (n : Nat) := Twin.word Universal.program ⟨Universal.entry,n,0⟩

private theorem separate {u v z b : Nat} (h : 5*u<4*v) (l : 0<z) :
    u*(z+20*b)<v*(z+16*b) := by
  have x := Nat.mul_lt_mul_of_pos_right h (by omega : 0<z+20*b)
  have y := Nat.mul_le_mul_left v (by omega : 4*(z+20*b)≤5*(z+16*b))
  rw [Nat.mul_assoc,Nat.mul_assoc] at x
  rw [Nat.mul_left_comm v,Nat.mul_left_comm v 5] at y
  omega

theorem grows {m n : Nat} (h : m<n) : (counted m).length<(counted n).length := by
  unfold counted Twin.word
  refine Nat.lt_of_le_of_lt (Alphabet.input_bound ..)
    (Nat.lt_of_lt_of_le (separate ?_ (Alphabet.size_pos ..)) (Alphabet.input_lower ..))
  rw [Twin.compact_length,Twin.compact_length]
  dsimp only
  have c := Nat.pow_le_pow_right (by decide : 0<2) h
  rw [Nat.pow_succ] at c
  have := Nat.two_pow_pos m
  omega

theorem determined {m n : Nat} : (counted m).length=(counted n).length ↔ m=n := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy m n with a|a|a
    · exact False.elim ((Nat.ne_of_lt (grows a)) h)
    · exact a
    exact False.elim ((Nat.ne_of_lt (grows a)) h.symm)
  rintro rfl
  rfl

def serial (p : Two.CM.Table) (s : Two.CM.State) :=
  Universal.number (Two.CM.program p) (Two.CM.start p s)

theorem unique {p p' : Two.CM.Table} {s s' : Two.CM.State} :
    (raw p s).length=(raw p' s').length ↔ packed p s=packed p' s' := by
  change (Weave.input (counted (serial p s))).length=(Weave.input (counted (serial p' s'))).length ↔
    counted (serial p s)=counted (serial p' s')
  rw [Weave.length,Weave.length]
  constructor
  · intro h
    exact congrArg counted (determined.mp (by omega))
  intro h
  rw [h]

end Rule30.TrackFlag.Fixed
