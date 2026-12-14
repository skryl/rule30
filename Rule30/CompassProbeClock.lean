import Rule30.CompassProbeWalk

/-!
The launch tape from the empty input has a new carry address
at every doubling. The same tape selects the moving gate without
any change to the controller or to the initial exterior.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Probe
open Ruler
open Arithmetic (Tape Transform Agree Unitriangular iterate)
open Odometer (blank)

def bound (i : Nat) := 64*2^i-10

private theorem unusual (i : Nat) : 32*2^i%5≠0 := by
  induction i with
  | zero => decide
  | succ i ih => rw [Nat.pow_succ,← Nat.mul_assoc];omega

theorem readback (u : Tape) (n : Nat) :
    mask (frame (put u) (32*n))=iterate step n u := by
  rw [orbit,mask.put]

private theorem witness (i : Nat) : iterate step (2^i) blank (bound i)=true := by
  rw [← readback,put.blank,mask,seed.clear _ (by
    have a := Nat.two_pow_pos i
    unfold loc bound;omega)]
  have a := Nat.two_pow_pos i
  have b := unusual i
  unfold rail loc bound
  have diff : ((-14:Int)-↑(64*2^i-10:Nat)+3*↑(32*2^i:Nat))%5<3 ↔
      ¬((-14:Int)-↑(64*2^i-10:Nat))%5<3 := by
    rcases (show 32*2^i%5=1 ∨ 32*2^i%5=2 ∨ 32*2^i%5=3 ∨ 32*2^i%5=4 by omega)
      with h|h|h|h <;> omega
  by_cases h : ((-14:Int)-↑(64*2^i-10:Nat))%5<3
  · rw [decide_eq_true h,decide_eq_false (by omega)];rfl
  rw [decide_eq_false h,decide_eq_true (by omega)];rfl

def clock : Odometer.Clock where
  step := Probe.step
  lawful := view.law 32
  bound := Probe.bound
  live := witness

def launch (x : Row) (n : Nat) := frame x (32*n)

set_option maxRecDepth 4000 in
theorem launch.seed (n : Nat) : launch Probe.seed n=put (clock.state n) := by
  have h := orbit blank n
  have q : clock.state n=iterate step n blank := rfl
  rw [q]
  rw [put.blank] at h
  exact h

theorem launch.ready {x : Row} (h : Ready x) (n : Nat) : Ready (launch x n) := by
  rw [launch,← h.whole,orbit]
  exact put.ready _

theorem launch.view (x : Row) (n t : Nat) (j : Int) :
    frame (launch x n) t j=run x (32*n+t) (j+↑(32*n+t:Nat)) := by
  rw [launch,← add,frame]

theorem frontAt {u : Tape} {d : Nat} (lo : Agree d u blank) (hi : u d=true) :
    Lead (put u) d := by
  constructor
  · rw [put.at,hi,Bool.xor_true]
  intro j hj h
  rw [put.agree lo _ hj,put.blank,seed.below _ h]

theorem lift (i m : Nat) :
    Agree (clock.tap i) (clock.state (2^i*m)) blank := by
  have ok : Unitriangular id := fun _ _ _ _ => rfl
  induction m with
  | zero => rw [Nat.mul_zero];exact fun _ _ => rfl
  | succ m ih =>
    rw [Nat.mul_succ]
    intro j hj
    exact (clock.same ok (2^i*m) i j hj).trans (ih j hj)

theorem nearest (i m : Nat) : Lead (launch seed (2^i*(2*m+1))) (clock.tap i) := by
  rw [launch.seed]
  apply frontAt (lift i _)
  have ok : Unitriangular id := fun _ _ _ _ => rfl
  have h := clock.flip ok (2^(i+1)*m) i
  have a := lift (i+1) m (clock.tap i) (clock.grows i)
  have eq : 2^i*(2*m+1)=2^(i+1)*m+2^i := by
    rw [Nat.pow_succ,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  rw [eq]
  unfold Odometer.Clock.sample at h
  simp only [id,a,blank,Bool.not_false] at h
  exact h

theorem reach (i : Nat) : i≤clock.tap i ∧ wait (clock.tap i)+5<32*2^i := by
  have a : i≤clock.tap i := by
    induction i with
    | zero => omega
    | succ i ih => have := clock.grows i;omega
  have b : clock.tap i≤64*2^i-10 := clock.bounded i
  have c := Nat.two_pow_pos i
  have h : 32*2^i%5≠0 := unusual i
  unfold wait
  omega

theorem growth (i k : Nat) : clock.tap i+k≤clock.tap (i+k) := by
  induction k with
  | zero => simp
  | succ k ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (clock.grows (i+k)))

theorem every (n : Nat) (positive : 0<n) :
    ∃ i, Lead (launch seed n) (clock.tap i) ∧
      wait (clock.tap i)+5<32*2^i := by
  obtain ⟨i,m,rfl⟩ := Ruler.decompose n positive
  exact ⟨i,nearest i m,(reach i).2⟩

theorem unlimited (k : Nat) :
    ∃ n d, Lead (launch seed n) d ∧ k≤d ∧ k≤wait d := by
  have a := (reach (20*k)).1
  exact ⟨_,_,nearest (20*k) 0,by omega,by unfold wait;omega⟩

theorem read (n w : Nat) :
    clock.decode id (mask (launch seed n)) w=n%2^w := by
  rw [launch.seed,mask.put]
  exact clock.read (show Unitriangular id from fun _ _ _ _ => rfl)
    _ _ _ (fun _ _ => rfl)

end Rule30.Rotor.Front.Pair.Compass.Probe
