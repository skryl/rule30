import Rule30.DoubleRelayBobbinTrackQuietWindow
import Rule30.DoubleRelayBobbinTrackQuietRetry

/-! A parallel version of the test. All thirteen ranks can be sampled
on a single physical Rule 30 row, even though the nominal command
dates depend on previous observations. Only the zero branch has to
be predicted, and a first high refutes that prediction. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet
open HiddenTile.Ivy.Fifo (Word)
open TrackBeacon (clock)
set_option Elab.async false

def sweepDate (k : Nat) (s : Hands) := s.elapsed+16381*2^k
def sweep (p : CTS.Program) (m : Nat) (x : Row) (k r : Nat) :=
  sweepDate k (hands p m x k)+2^(k+14)*r
def Clear (p : CTS.Program) (m : Nat) (x : Row) (k r : Nat) :=
  ∀i,i<13 → ray x (k+i) (sweep p m x k r)=false

variable {p : CTS.Program} {m k i : Nat} {x : Row}

theorem projected (h : ∀a,a<i → bit p m x (k+a)=false) :
    (hands p m x (k+i)).elapsed+3*2^k=(hands p m x k).elapsed+3*2^(k+i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have g := ih (fun a l => h a (by omega))
    have z := h i (by omega)
    rw [bit] at z
    rw [Nat.add_succ,hands,z,advance,skip,Nat.pow_succ]
    simp only [Bool.false_eq_true,if_false,number,Nat.mul_zero,Nat.add_zero]
    omega

theorem sweep_delay (h : ∀a,a<i → bit p m x (k+a)=false) (l : i<13) (r : Nat) :
    ∃n,sweep p m x k r=late (k+i) (date (k+i) (hands p m x (k+i))) n := by
  have g := projected h
  have e : date (k+i) (hands p m x (k+i))+3*2^k=
      (hands p m x k).elapsed+2^(k+i+2) := by
    rw [date,Nat.pow_add 2 (k+i) 2]
    omega
  have f : sweep p m x k r+3*2^k=(hands p m x k).elapsed+2^(k+14)*(r+1) := by
    rw [sweep,sweepDate,Nat.mul_succ,Nat.pow_add 2 k 14]
    omega
  obtain ⟨n,c⟩ := Nat.dvd_mul_right_of_dvd
    (Nat.pow_dvd_pow 2 (show k+i+2≤k+14 by omega)) (r+1)
  cases n with
  | zero =>
    rw [Nat.mul_zero] at c
    exact False.elim ((Nat.ne_of_gt (Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos r))) c)
  | succ n =>
    refine ⟨n,?_⟩
    rw [c,Nat.mul_succ] at f
    unfold late
    omega

theorem same_row {w : Word} (h : ∀a,a<i → bit p m (board w) (k+a)=false)
    (l : i<13) (r : Nat) :
    ray (board w) (k+i) (sweep p m (board w) k r)=bit p m (board w) (k+i) := by
  obtain ⟨n,e⟩ := sweep_delay h l r
  rw [e,periodic]
  rfl

theorem clear (p : CTS.Program) (m : Nat) (w : Word) (k r : Nat) :
    Clear p m (board w) k r ↔ Dark (bit p m (board w)) k := by
  constructor
  · intro h i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro l
      rw [←same_row (fun a t => ih a t (by omega)) l r]
      exact h _ l
  intro h i l
  rw [same_row (fun a t => h a (by omega)) l r]
  exact h _ l

theorem chronological (p : CTS.Program) (m : Nat) (x : Row) (k r : Nat) :
    sweep p m x k r<sweep p m x (k+1) r := by
  have b := Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : k+14≤k+1+14))
  rw [sweep,sweep,sweepDate,sweepDate,hands,advance,Nat.pow_succ 2 k]
  dsimp only
  have := Nat.two_pow_pos k
  omega

end Rule30.DoubleRelay.Bobbin.Track.Quiet
