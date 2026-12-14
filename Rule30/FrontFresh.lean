import Rule30.FrontSignal

/-!
A direct bit copy every 390 ticks into previously untouched sites.
These are single raw cells at absolute coordinates −504−96*n. No
subtraction of a background value is needed at these checkpoints.
-/
namespace Rule30.Rotor.Front
open Ruler

def safe (k x y : Nat) : Nat → Bool
  | 0 => true
  | n+1 => if LowEq x y k then safe k (E x) (E y) n else false

theorem earlier {k x y n : Nat} (q : safe k x y n=true) (t : Nat) (l : t<n) :
    LowEq (evolve x t) (evolve y t) k := by
  induction n generalizing x y t with
  | zero => omega
  | succ n ih =>
    rw [safe] at q
    split at q
    next h =>
      cases t with
      | zero => exact h
      | succ t => rw [evolve,evolve];exact ih q _ (by omega)
    contradiction

set_option maxRecDepth 25000
set_option maxHeartbeats 15000000

private theorem normal :
    safe 2297 stock pairStock 1950=true := by decide +kernel

private theorem changed :
    safe 2316 copyWord (evolve pairStock 9) 1941=true := by decide +kernel

private theorem far (t : Nat) (j : Int) (h : j+2*t<0) :
    branch false t j=frame ground t j := by
  by_cases l : t<9
  · rw [branch,if_pos l];exact before h
  have e : branch false t j=frame (frame start 9) (t-9) j := by
    rw [branch,if_neg l,source_values.2]
    apply light_cone
    intro k _ q
    exact if_neg (by omega)
  rw [e,← add,show 9+(t-9)=t by omega]
  exact before h

theorem quiet (b : Bool) {t : Nat} (h : t<1950) {j : Int}
    (l : j≤ -2454+offset b) : branch b t j=frame ground t j := by
  by_cases low : j< -4750
  · cases b
    · exact far _ _ (by omega)
    rw [original];exact before (by omega)
  let i := (j+4750).toNat
  have eq : -4750+↑i=j := by unfold i;omega
  have g := ground_read t (by omega) i (by unfold offset at l;unfold i;split at l <;> omega)
  rw [eq] at g
  rw [g]
  cases b
  · by_cases lt : t<9
    · rw [← g];exact far _ _ (by simp [offset] at l;omega)
    have q := (earlier changed (t-9) (by omega)).read i (by simp [offset] at l;unfold i;omega)
    rw [← evolve_add,show 9+(t-9)=t by omega] at q
    rw [branch,if_neg lt,source_values.2,← q,← eq]
    exact altered.after _ _
  rw [original,← (earlier normal _ h).read i (by simp [offset] at l;unfold i;omega),← eq]
  exact packed.after _ _

def checkAt (n : Nat) := 1950+390*n
def receiver (n : Nat) := -2454-486*(n:Int)

theorem anchor_date (n : Nat) : date n 0=checkAt n := rfl

theorem anchor_site (n : Nat) (b : Bool) : site b n 0=receiver n+offset b := by
  rw [site,anchor];rfl

theorem untouched (b : Bool) (n : Nat) {t : Nat} (h : t<checkAt n) {j : Int}
    (l : j≤receiver n+offset b) : branch b t j=frame ground t j := by
  by_cases low : t<1950
  · exact quiet b low (by unfold receiver at l;omega)
  have z := current b (Nat.le_of_not_lt low)
  have u := (band (r:=(t-1950)%390) (by omega)).2.2
  apply z.2
  unfold distance
  unfold checkAt at h
  unfold receiver at l
  omega

theorem fresh (b : Bool) (n : Nat) :
    Leftmost (branch b (checkAt n)) (frame ground (checkAt n)) (receiver n+offset b) := by
  rw [← anchor_date,← anchor_site];exact front _ _ (by decide)

theorem background_off (n : Nat) (b : Bool) :
    frame ground (checkAt n) (receiver n+offset b)=false := by
  exact (background b n 0 (-2454)).trans one.2

theorem output_on (b : Bool) (n : Nat) :
    branch b (checkAt n) (receiver n+offset b)=true := by
  have z := (fresh b n).1
  rw [background_off] at z
  simpa using z

/-- An input at tick 9 is transmitted to infinitely many untouched
positions. The copy is literal and each checkpoint occurs at the
same coordinate and time for both values of the input. -/
theorem copy (b : Bool) (n : Nat) :
    branch b (checkAt n) (receiver n)=b ∧
    ∀ t<checkAt n, branch b t (receiver n)=frame ground t (receiver n) := by
  refine ⟨?_,fun t h => untouched b n h (by cases b <;> simp [offset] <;> omega)⟩
  cases b
  · rw [(fresh false n).2 _ (by simp [offset];omega)]
    simpa [offset] using background_off n true
  simpa [offset] using output_on true n

theorem physical (n : Nat) :
    run start (1950+390*n) (-504-96*(n:Int))=true ∧
    run (source false) (1941+390*n) (-513-96*(n:Int))=false ∧
    Fresh.First start (receiver n) (checkAt n) := by
  have u := (copy true n).1
  rw [original,frame,show receiver n+↑(checkAt n)= -504-96*(n:Int) by
      unfold receiver checkAt;omega] at u
  have v := (copy false n).1
  rw [branch,if_neg (by unfold checkAt;omega),frame,show checkAt n-9=1941+390*n by
      unfold checkAt;omega,show receiver n+↑(1941+390*n:Nat)= -513-96*(n:Int) by
      unfold receiver;omega] at v
  refine ⟨u,v,fun t h => ?_,?_⟩
  · rw [← original];exact (copy true n).2 _ h
  have q := (fresh true n).1
  simpa only [offset,if_true,Int.add_zero,original] using q

end Rule30.Rotor.Front
