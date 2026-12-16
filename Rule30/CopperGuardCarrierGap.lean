import Rule30.CopperGuardCarrierAppend
import Rule30.Plan.Pinned

/-!
An independent westbound input for the same 00111 detector.
A stripe and a blank gap shrink towards the stationary receiver.
Every site to the east of the single incoming bit is free.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier
open Plan.Pinned (Held pin_of_alternating)

def Gap (x : Row) (d : Nat) :=
  (∀ i< -(d:Int)-2, x i=decide (i%2=1)) ∧ x (-(d:Int)-2)=true ∧
    x (-(d:Int)-1)=false ∧ (∀ i, -(d:Int)≤i → i<↑d → x i=false)

def arm (d : Nat) (y : Row) : Row := fun i =>
  if i< -(d:Int)-2 then decide (i%2=1)
  else if i= -(d:Int)-2 then true
  else if i<↑d then false else y i

theorem armed (d : Nat) (y : Row) : Gap (arm d y) d ∧ arm d y d=y d := by
  refine ⟨⟨fun _ k => if_pos k,?_,?_,?_⟩,?_⟩
  · simp [arm]
  · rw [arm,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  · intro i l u
    rw [arm,if_neg (by omega),if_neg (by omega),if_pos u]
  rw [arm,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem shrink {x : Row} {d : Nat} (h : Gap x (d+1)) :
    Gap (step x) d ∧ step x d=x ↑(d+1) := by
  obtain ⟨p,b,c,z⟩ := h
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i e
    rw [step,p (i-1) (by omega)]
    have k : (x i || x (i+1))=true := by
      by_cases a : i= -↑(d+1)-2
      · rw [a,b];rfl
      rw [p _ (by omega)]
      by_cases v : i+1= -↑(d+1)-2
      · rw [v,b,Bool.or_true]
      rw [p _ (by omega),Bool.or_eq_true]
      simp only [decide_eq_true_iff];omega
    unfold localRule
    rw [k]
    by_cases a : i%2=1
    · rw [decide_eq_true a,decide_eq_false (by omega)];rfl
    rw [decide_eq_false a,decide_eq_true (by omega)];rfl
  · rw [step,show -(d:Int)-2-1= -↑(d+1)-2 by omega,b,
      show -(d:Int)-2= -↑(d+1)-1 by omega,c,z _ (by omega) (by omega)];rfl
  · rw [step,show -(d:Int)-1-1= -↑(d+1)-1 by omega,c,
      z _ (by omega) (by omega),z _ (by omega) (by omega)];rfl
  · intro i l u
    rw [step,z _ (by omega) (by omega),z _ (by omega) (by omega),
      z _ (by omega) (by omega)];rfl
  rw [step,z _ (by omega) (by omega),z _ (by omega) (by omega),Int.natCast_succ]
  simp [localRule]

theorem approach {x : Row} {d : Nat} (h : Gap x d) (t : Nat) (l : t≤d) :
    Gap (run x t) (d-t) ∧ run x t ↑(d-t)=x d := by
  induction t with
  | zero => exact ⟨h,rfl⟩
  | succ t ih =>
    obtain ⟨g,w⟩ := ih (by omega)
    rw [show d-t=d-(t+1)+1 by omega] at g w
    have a := shrink g
    exact ⟨a.1,a.2.trans w⟩

theorem home {x : Row} (h : Gap x 0) :
    Held x (-3) ∧ x (-2)=true ∧ x (-1)=false := by
  obtain ⟨p,b,c,_⟩ := h
  refine ⟨pin_of_alternating ⟨?_,?_⟩,b,c⟩
  · rw [p _ (by decide)];rfl
  intro i e
  rw [p _ (by omega),p _ (by omega)]
  by_cases a : i%2=1
  · rw [decide_eq_true a,decide_eq_false (by omega)];rfl
  rw [decide_eq_false a,decide_eq_true (by omega)];rfl

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier
