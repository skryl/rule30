import Rule30.BobbinLogicTailPrimeEpochCyclePatch
import Rule30.BobbinLogicTailPrimeEpochCycleWords

/-!
The full cycle also acts on the live higher carry digits of the seed.
At every phase, every assignment to an arbitrary finite band of higher
digits occurs exactly once per block. The output of the current
instruction permutes the assignments independently of still higher
values, and the full cycle acts transitively at every width.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle
open RingScan
open Ruler (frame)

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x : Row} {d k i j m : Nat} {R : Nat → Nat}

def Stations (x : Row) (R : Nat → Nat) := ∀k, Drive x (R k) 1 k

theorem Patch.stations (h : Patch x d) :
    ∃R, Stations x R ∧ ∀k,R k≤d+2^(k+1) := by
  have e (k : Nat) : ∃r,Drive x r 1 k ∧ r≤d+2^(k+1) := by
    obtain ⟨r,l,a,_⟩ := h.alphabet k
    exact ⟨r,a,l⟩
  exact ⟨fun k => Classical.choose (e k),fun k => (Classical.choose_spec (e k)).1,
    fun k => (Classical.choose_spec (e k)).2⟩

theorem Stations.above (h : Stations x R) (k m : Nat) : R k<R (k+1+m) := by
  induction m with
  | zero => exact (h k).farther (h (k+1))
  | succ m ih => exact Nat.lt_trans ih ((h _).farther (h _))

def launch (x : Row) (k t : Nat) := frame x (duration 1 k*t)
def digit (x : Row) (R : Nat → Nat) (k m t : Nat) := launch x k t (-↑(R m))
def upper (x : Row) (R : Nat → Nat) (k i m t : Nat) :=
  digit x R k (k+1+m) (i+2^(k+1)*t)

theorem Stations.anti (h : Stations x R) (k m : Nat) : Anti (digit x R k m) m := by
  have e : Anti (fun i => frame x i (-↑(R m))) m := by
    simpa only [Nat.one_mul] using (h m).anti
  exact e.odd (p:=duration 1 k) (by rw [duration,Nat.one_mul,Nat.pow_succ];omega)

theorem Stations.digits (h : Stations x R) (k i : Nat) : Digits (upper x R k i) := by
  intro m t
  rw [upper,upper,Nat.mul_add,←Nat.add_assoc,←Nat.pow_add]
  exact h.anti _ _ _

/-- Every high word occurs at this phase, and the next occurrence
is exactly one full block of 2^m program cycles later. -/
theorem Stations.once (h : Stations x R) (k i m : Nat) (w : Fin m → Bool) :
    ∃j<2^m,∀t,read (upper x R k i) m t=w ↔ t%2^m=j := by
  obtain ⟨j,l,e⟩ := (h.digits k i).find m w
  exact ⟨j,l,fun t => by rw [←e,(h.digits k i).exact,Nat.mod_eq_of_lt l]⟩

theorem Stations.permutation (h : Stations x R) (k i m : Nat) (w : Fin m → Bool) :
    ∃v : Fin m → Bool,
      (∃t<2^m,read (upper x R k i) m t=w ∧ read (upper x R k (i+1)) m t=v) ∧
      ∀j,read (upper x R k i) m j=w ↔ read (upper x R k (i+1)) m j=v :=
  (h.digits k i).transfer (h.digits k (i+1)) m w

theorem Stations.turn (h : Stations x R) (k i j : Nat) :
    action x (R k) 1 k (i+2^(k+1)*j)=action x (R k) 1 k i := by
  unfold action
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ,←Nat.add_assoc,(h k).wrap,ih]

/-- Read the output word directly from the commanded suffix. -/
theorem Stations.live (h : Stations x R) (k i j m : Nat) :
    let data := tail (launch x k (i+2^(k+1)*j)) (R k)
    let result := action x (R k) 1 k i data
    upper x R k (i+1) m j=result (R (k+1+m)-(R k+1)) := by
  dsimp only
  have a := (h k).autonomous (i+2^(k+1)*j)
  rw [h.turn] at a
  rw [launch,←a,upper,digit,launch,tail,Nat.add_sub_of_le (h.above k m),
    show i+1+2^(k+1)*j=i+2^(k+1)*j+1 by omega]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle
