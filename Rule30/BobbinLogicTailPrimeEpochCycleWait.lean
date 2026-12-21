import Rule30.BobbinLogicTailPrimeEpochCyclePort

/-!
A bounded prefix can be sampled once per tick or once per long
command. The three register cells have the same transition law on
either schedule. All remaining cells keep evolving during the wait.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle.Port
open RingScan
open Ruler (frame)

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x y : Row} {r n k : Nat}

def Returns (x : Row) (r n : Nat) := Before x (frame x n) r

def pace (k : Nat) := 8*2^(k+1)+1

theorem Returns.phase (h : Returns x r n) (i : Nat) : Returns (frame x i) r n := by
  unfold Returns
  rw [←Ruler.add,Nat.add_comm,Ruler.add]
  exact Before.later h i

theorem Returns.times (h : Returns x r n) (j : Nat) : Returns x r (n*j) := by
  induction j with
  | zero => rw [Returns,Nat.mul_zero,Ruler.origin];exact fun _ _ => rfl
  | succ j ih =>
    intro z l
    rw [Nat.mul_succ,Ruler.add]
    exact (ih z l).trans ((h.phase (n*j)) z l)

theorem Returns.replace (h : Returns x r n) (a : Before y x r) : Returns y r n :=
  fun z l => (a z l).trans ((h z l).trans ((a.later n) z l).symm)

/-- Changing only the last cell of a returning controller also
preserves the return time. -/
theorem Returns.last (h : Returns x (r+1) n) (a : Before y x r) : Returns y (r+1) n := by
  by_cases e : y (-↑r)=x (-↑r)
  · apply h.replace
    intro z l
    by_cases b : -↑r<z
    · exact a z b
    rwa [show z= -↑r by omega]
  have v : Rightmost y x (-↑r) := ⟨e,a⟩
  intro z l
  by_cases b : -↑r<z
  · exact (a z b).trans ((h z l).trans ((a.later n) z b).symm)
  rw [show z= -↑r by omega]
  have f := (Ruler.front v n).1
  rw [←h (-↑r) (by omega)] at f
  exact (show ∀a b c : Bool,a≠b → c≠b → a=c by decide) _ _ _ e f

theorem Returns.extend (h : Returns x r n) : Returns x (r+1) (2*n) := by
  by_cases e : x (-↑r)=frame x n (-↑r)
  · have a : Returns x (r+1) n := by
      intro z l
      by_cases b : -↑r<z
      · exact h z b
      rwa [show z= -↑r by omega]
    rw [Nat.mul_comm]
    exact a.times 2
  have d : Drive x r n 0 := by
    rw [Drive,Nat.pow_zero,Nat.mul_one]
    exact ⟨e,h⟩
  have z := d.period 0
  rw [Ruler.origin,Nat.zero_add,show 2^(0+1)=2 by decide,Nat.mul_comm] at z
  exact fun _ l => z _ (by omega)

theorem Returns.wait (h : Returns x r n) : Returns x (r+3) (8*n) := by
  have g := h.extend.extend.extend
  rwa [show 2*(2*(2*n))=8*n by omega] at g

theorem Returns.strobe (h : Returns x r (2^(k+1))) (i : Nat) :
    Before (frame x i) (frame x (pace k*i)) (r+3) := by
  rw [pace,Nat.add_mul,Nat.one_mul,Ruler.add]
  exact Before.later (h.wait.times i) i

theorem Returns.read (h : Returns x r (2^(k+1))) (i : Nat) :
    data x r (pace k*i)=data x r i := by
  have q := h.strobe i
  rw [data,data,a,a,a,a,a,a,←q _ (by omega),←q _ (by omega),←q _ (by omega)]

/-- Return of the bits that control a changing higher digit. -/
theorem controls (h : Drive x r 1 (k+1)) : Returns x r (2^(k+1)) := by
  rw [Drive,Nat.one_mul] at h
  exact h.2

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle.Port
