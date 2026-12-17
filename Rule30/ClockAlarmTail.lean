import Rule30.ClockAlarmStation

/-!
The half-line used to close the alarm can be prepared with only
finitely many changes to a fixed alternating left background.
-/
namespace Rule30.ClockAlarm
open Ruler (frame)
open ClockSelector (checker odd still)
open ClockSelector.Background (sky recover)
open Quad.Glider.Courier (Below rewind rewind_low)
open HiddenTile (Strip)

def stripe (b : Bool) : Nat := if b then 21 else 10

theorem synchronize : ∀ b a c : Bool,
    recover (stripe b) 5 a c = recover (stripe b) 5 false false := by
  decide

theorem segment (j : Int) (p : Nat) (r : Int) :
    Strip (checker j p) r 5 (stripe (checker j p r)) := by
  have z : ∀ b : Bool, ∀ i : Fin 5,
      (stripe b).testBit i = (b ^^ odd i) := by decide
  intro i hi
  rw [z _ ⟨i,hi⟩]
  apply Bool.eq_iff_iff.mpr
  simp [checker,odd]
  omega

variable {x : Row} {j c : Int} {p n : Nat}

theorem prior_checker (h : Below (frame x 1) (checker j p) c) :
    Below x (checker j (p+1)) (c-5) := by
  have eq : frame (checker j (p+1)) 1=checker j p := by
    funext k
    rw [still,checker,odd,odd]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  have s := segment j p (c-5)
  have a : Strip (frame x 1) (c-5) 5 (stripe (checker j p (c-5))) := by
    intro i hi
    rw [h _ (by omega)]
    exact s i hi
  have b : Strip (frame (checker j (p+1)) 1) (c-5) 5 (stripe (checker j p (c-5))) := by
    rw [eq];exact s
  have r := (ClockSelector.Background.scan a).trans (synchronize _ _ _)
  have q := (ClockSelector.Background.scan b).trans (synchronize _ _ _)
  have e := r.trans q.symm
  have low : Below (frame x 1) (frame (checker j (p+1)) 1) (c-5) := by
    rw [eq]
    exact fun i hi => h i (by omega)
  exact low.back (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem retreat (h : Below (frame x n) (checker j p) c) :
    Below x (checker j (p+n)) (c-5*↑n) := by
  induction n generalizing x with
  | zero => rw [Ruler.origin] at h;simpa using h
  | succ n ih =>
    rw [Nat.add_comm n 1,Ruler.add] at h
    have f := prior_checker (ih h)
    rw [show p+n+1=p+(n+1) by omega,show c-5*↑n-5=c-5*↑(n+1:Nat) by omega] at f
    exact f

theorem west (x : Row) (j : Int) (n : Nat) (i : Int) (hi : i< -6*↑(deadline n)) :
    install x j n i = decide (i%2=0) := by
  have f := retreat (rewind_low (sky 0) (checker (seam j n) 1) (seam j n) (deadline n))
  rw [install,shift,place,wall,Quad.Glider.Courier.paste,if_pos (by omega),f _ (by omega),
    checker,odd]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

end Rule30.ClockAlarm
