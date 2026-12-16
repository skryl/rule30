import Rule30.CopperGuardDrain

/-!
Once the empty launch is bookmarked, every later return at least
as deep as its gap marks one full period. The scout counts these
returns without resetting its position or measuring their duration.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
open CTS (Program)
open Queue (launch panel)
open Queue.Echo (Trace Launch compareAt Scan)

def Beat (L : Trace) (e z v : Nat) :=
  z<v ∧ compareAt L v e false ∧ ∀ t, z<t → t<v → compareAt L t e true

variable {L : Trace} {e z u v k : Nat} {p : Program}

theorem Beat.unique (a : Beat L e z u) (b : Beat L e z v) : u=v := by
  by_cases h : u<v
  · have := Scan.unique a.2.1 (b.2.2 _ a.1 h);contradiction
  by_cases g : v<u
  · have := Scan.unique b.2.1 (a.2.2 _ b.1 g);contradiction
  omega

theorem depth (h : Launch p L e k []) (n : Nat) :
    compareAt L (e+n) e (decide (¬2^k ∣ n)) := by
  let q := panel p
  obtain ⟨i,m,a⟩ := Ruler.decompose (2^k+n) (Nat.add_pos_left (Nat.two_pow_pos k) n)
  have c : q.touch (L (e+n)) i := by rw [h,Queue.vacant,a];exact q.tagged ..
  have d : q.touch (L e) k := by rw [h.here];exact q.touched ..
  have f : 2^k ∣ n ↔ k≤i := by
    constructor
    · intro b
      have w : 2^k ∣ 2^i*(2*m+1) := a ▸ Nat.dvd_add (Nat.dvd_refl _) b
      by_cases l : k≤i
      · exact l
      have g := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show i+1≤k by omega)) w
      rw [Nat.pow_succ] at g
      have := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) g
      omega
    intro b
    have g : 2^k ∣ 2^k+n := by
      rw [a]
      exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ b) _
    simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub g (Nat.dvd_refl (2^k))
  simpa only [compareAt,f,Nat.not_le] using Queue.Echo.order c d

def line (e k i : Nat) := e+i*2^k

theorem beat (h : Launch p L e k []) (i : Nat) :
    Beat L e (line e k i) (line e k (i+1)) := by
  have p := Nat.two_pow_pos k
  unfold line
  refine ⟨by rw [Nat.succ_mul];omega,?_,?_⟩
  · have g : 2^k ∣ (i+1)*2^k := Nat.dvd_mul_left ..
    simpa only [decide_eq_false (not_not_intro g)] using depth h ((i+1)*2^k)
  intro t l r
  rw [Nat.succ_mul] at r
  have f : ¬2^k ∣ t-e := by
    intro g
    have u := Nat.dvd_sub g (Nat.dvd_mul_left (2^k) i)
    have := Nat.le_of_dvd (by omega : 0<t-e-i*2^k) u
    omega
  simpa only [decide_eq_true f,Nat.add_sub_of_le (by omega : e≤t)] using depth h (t-e)

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
