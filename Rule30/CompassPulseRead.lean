import Rule30.CompassPulseGate

/-!
Decode the register at a decision, independently of the control
word's values. The decoder uses only the requested raw tap cells.
The common suffix to the right of the parity ray supplies constants
for the lower-order phase bits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pulse.Job
open HeadContact (single Train)
variable (q : Job)

def tap (j : Nat) := single.ray (q.i+j)

theorem tap_zero : q.tap 0=q.r := rfl

theorem tap_strict {i j : Nat} (h : i<j) : q.tap j<q.tap i := by
  have a := single.increasing (show q.i+i<q.i+j by omega)
  unfold tap Train.ray
  omega

theorem tap_le (j : Nat) : q.tap j≤q.r := by
  by_cases e : j=0
  · rw [e,q.tap_zero];exact Int.le_refl _
  have g := q.tap_strict (show 0<j by omega)
  rw [q.tap_zero] at g
  omega

theorem tap_range (j : Nat) (hj : j<q.width) : q.low≤q.tap j ∧ q.tap j≤q.r :=
  ⟨Int.le_of_lt (q.tap_strict hj),q.tap_le j⟩

def view (x : Row) : Row := fun j => if q.r<j then single.phase q.L j else x j

def decode (x : Row) (n : Nat) :=
  (single.count (q.view x) (q.i+n)/q.P+(2^n-1))%2^n

theorem time_read (b : Nat) : q.read b=single.phase (q.time b+q.L) := by
  rw [single.phase_add,show single.period=1 from rfl,Nat.one_mul]
  rfl

theorem read_high (b : Nat) (j : Int) (hj : q.r<j) :
    q.read b j=single.phase q.L j := by
  have a : ∀ k≥q.r+1, q.old b k=single.seed k :=
    fun k hk => single.armed q.i (b+1) k (show q.r<k by omega)
  rw [read,Ruler.same a _ j (by omega),Train.phase,show single.period=1 from rfl,Nat.one_mul]

theorem decoded (x : Row) (b n : Nat) (h : ∀ j<n, x (q.tap j)=q.read b (q.tap j)) :
    q.decode x n=b%2^n := by
  have e : single.count (q.view x) (q.i+n)=(q.time b+q.L)%2^(q.i+n) := by
    have idLaw : Arithmetic.Unitriangular id := fun _ _ _ _ => rfl
    apply single.clock.read idLaw
    intro j hj
    rw [Odometer.Clock.sample,id_eq,single.cell,←q.time_read,Train.memory,
      show single.site-1-↑(single.clock.tap j)=single.ray j by unfold Train.ray Train.distance;omega,
      view]
    by_cases low : j<q.i
    · have right : q.r<single.ray j := by
        have u := single.increasing low
        unfold r Train.ray
        omega
      rw [if_pos right,q.read_high _ _ right]
    obtain ⟨k,rfl⟩ : ∃ k, j=q.i+k := ⟨j-q.i,by omega⟩
    rw [show single.ray (q.i+k)=q.tap k from rfl,if_neg (Int.not_lt.mpr (q.tap_le k))]
    exact h k (by omega)
  have less : q.L<q.P := by have := q.speed;omega
  have val : (q.time b+q.L)/q.P=b+1 := by
    rw [time,Nat.mul_add_div (by omega),Nat.div_eq_of_lt less,Nat.add_zero]
  have a : 0<2^n := Nat.two_pow_pos n
  rw [decode,e,Nat.pow_add,show 2^q.i=q.P from rfl,Nat.mod_mul_right_div_self,val,
    Nat.mod_add_mod,show b+1+(2^n-1)=b+2^n by omega,Nat.add_mod_right]

theorem recover (b n : Nat) (h : n≤q.width) : q.decode (q.decision b) n=b%2^n := by
  apply q.decoded
  intro j hj
  obtain ⟨a,c⟩ := q.tap_range j (by omega)
  exact q.bank b _ a c

end Rule30.Rotor.Front.Pair.Compass.Pulse.Job
