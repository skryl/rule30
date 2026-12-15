import Rule30.DoubleTapeStrideContact
import Rule30.DoubleTapeRepeat

/-! Nothing is installed at the meeting time. A single fixed outgoing
pulse has an exact dyadic recurrence on each bounded interval of rays.
A distant east marker reaches this interval through undisturbed stock.
All lower rows can be checked against the no-marker control up to and
including the meeting tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Stride.Echo
open Ruler
set_option Elab.async false

def point (n : Nat) : Int := -2+909*n
def time (n : Nat) := 1010*n
def target (n : Nat) : Row := fun j => if j=point n then false else stock 0 j
def drive (y : Row) : Row := fun j => y j ^^ patch j
def Flight (x : Row) (n : Nat) := Lane .right x 0 (point n-3)
def edge (w : Nat) : Int := -6-w
def Wait (n w : Nat) := ∃ m : Nat, n=2^w*m
def joined (x : Row) (n w : Nat) : Row := fun i =>
  if i<edge w then stock 0 i else frame (drive x) (time n) i

variable {x : Row} {n w : Nat}

theorem target.flight (n : Nat) : Flight (target n) n := by
  refine ⟨?_,head ?_,?_⟩
  · unfold Aligned point
    change _=90
    omega
  · intro i hi
    have e : stock 0 (point n-3+i)=stock 0 (-5+i) := by
      unfold stock
      exact bit.same (by unfold point;omega)
    have f (i : Fin 5) : (if i.val=3 then false else stock 0 (-5+i.val))=
        (17:Nat).testBit i.val := by decide +revert +kernel
    simp only [target,e,show (point n-3+↑i=point n)↔(i=3) by omega]
    exact f ⟨i,hi⟩
  intro j lt
  rw [target,if_neg (by omega),Bool.false_and,Bool.xor_false]

theorem target.toggle (n : Nat) (i : Int) :
    target n i=(stock 0 i ^^ decide (i=point n)) := by
  rw [target]
  by_cases eq : i=point n
  · rw [if_pos eq,decide_eq_true eq,eq,stock,bit.same (j:=93) (by unfold point;omega)]
    decide
  rw [if_neg eq,decide_eq_false eq,Bool.xor_false]

theorem drive.high (x : Row) (u : Nat) (i : Int) (hi : -6≤i) :
    frame (drive x) u i=frame x u i := by
  apply same (a:=-6) _ u i hi
  intro j lo
  rw [drive,patch.high _ lo,Bool.xor_false]

theorem drive.front (x : Row) (t : Nat) : Rightmost (frame (drive x) t) (frame x t) (-7) := by
  apply Ruler.front
  refine ⟨?_,?_⟩
  · rw [drive,show patch (-7)=true by decide]
    cases x (-7) <;> decide
  intro j lt
  rw [drive,patch.high _ (by omega),Bool.xor_false]

theorem Flight.arrive (h : Flight x n) :
    Lane .right (frame x (time n)) (time n) (-5) ∧
    Clean x 0 (time n) (-5) := by
  have a := Lane.right h (101*n)
  rwa [show 10*(101*n)=time n by unfold time;omega,Nat.zero_add,
    show point n-3-9*↑(101*n:Nat)= -5 by unfold point;omega] at a

theorem Flight.early (h : Flight x n) (u : Nat) (le : u≤time n) (i : Int) (hi : i< -5) :
    frame x u i=stock u i := by
  by_cases eq : u=time n
  · subst u;exact h.arrive.1.early i hi
  simpa using h.arrive.2 u (by omega) i (by omega)

theorem Flight.separate (h : Flight x n) (u : Nat) (le : u≤time n) (i : Int) (hi : i< -6) :
    frame (drive x) u i=frame pulse u i := by
  apply Stride.clear (j:=-6) (t:=time n) _ _ u le i hi
  · intro j lo
    rw [drive,pulse,Lane.early h _ (by unfold point;omega)]
  intro v lt j lo hj
  rw [drive.high _ _ _ lo,same pulse.high _ j lo,phase,Nat.zero_add]
  simpa using h.arrive.2 v lt j (by omega)

theorem Flight.silent (h : Flight x n) (u : Nat) (le : u≤time n) (i : Int) :
    (frame (drive x) u i ^^ frame x u i)=(frame pulse u i ^^ stock u i) := by
  by_cases hi : i< -6
  · rw [h.separate u le _ hi,h.early _ le _ (by omega)]
  rw [drive.high _ _ _ (by omega),same pulse.high _ _ (by omega),phase,Nat.zero_add]
  simp

theorem Wait.recur (p : Wait n w) : Returns pulse (edge w) (time n) := by
  have back : Returns pulse (-6) 1010 := by
    intro i hi
    rw [same pulse.high _ _ hi,pulse.high _ hi,phase,stock,stock]
    exact bit.same (by omega)
  obtain ⟨m,rfl⟩ := p
  have e := (back.deep w).repeatAt m 0
  rwa [Nat.add_zero,Ruler.origin,Nat.mul_assoc] at e

theorem Flight.contact (h : Flight x n) (p : Wait n w) (room : 10≤w) :
    ∀ i<0, joined x n w i=Echo.contact i := by
  intro i hi
  rw [joined,Echo.contact]
  by_cases low : i<edge w
  · rw [if_pos low,if_neg (by unfold edge at low;omega)]
    exact (pulse.low _ (by unfold edge at low;omega)).symm
  rw [if_neg low]
  by_cases below : i< -6
  · rw [h.separate _ (Nat.le_refl _) _ below,p.recur _ (by omega),if_neg (by omega)]
  rw [drive.high _ _ _ (by omega),pulse.high _ (by omega)]
  by_cases l : i< -5
  · rw [h.early _ (Nat.le_refl _) _ l,if_neg (by omega),stock,stock]
    exact bit.same (by unfold time;omega)
  have a := h.arrive.1.2.1.1 (i+5).toNat (by change _<5;omega)
  rw [show (-5:Int)+↑(i+5).toNat=i by omega] at a
  have e (z : Fin 5) : Form.right.word.testBit z.val=
      (if -5+(z.val:Int)= -2 then false else stock 0 (-5+z.val)) := by decide +revert +kernel
  rw [a,e ⟨(i+5).toNat,by omega⟩]
  dsimp only
  rw [show (-5:Int)+↑(i+5).toNat=i by omega]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Stride.Echo
