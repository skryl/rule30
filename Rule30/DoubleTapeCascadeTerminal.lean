import Rule30.DoubleTapeCascadeMount

/-! The unbounded-width borrow chain with the fixed stationary detector.
Only the original command cell changes between the two modes. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm
open Ruler
set_option Elab.async false

def terminal (b : Nat) (q : Bool) := mount (infinite b q) (-16*width b) (width b)

private theorem guarded (b : Nat) (q : Bool) :
    frame (infinite b q) (8*width b) (-16*width b+1)=true := by
  have p := ((infinite.train b q 1).tail (k:=width b)
    (by rw [List.length_append,digits.length];omega)).1
  have drop : (digits b (width b) ++ List.replicate 1 (0:Digit)).drop (width b)=List.replicate 1 0 := by
    generalize e : digits b (width b)=ds
    have a := digits.length b (width b)
    rw [e] at a
    rw [←a,List.drop_left]
  rw [drop] at p
  have s : Stage (frame (infinite b q) (8*width b)) (0-16*width b-16) 0 := p.1
  rw [show (-16:Int)*width b+1=0-16*width b-16+17 by omega]
  exact s.2

theorem terminal.eventually (b : Nat) (q : Bool) :
    detector.eventually (terminal b q) ↔ q=true ∧ b=0 := by
  rw [terminal,mount.eventually (guarded b q),frame,
    show (-16:Int)*width b+↑(8*width b:Nat)= -8*width b by omega,
    (infinite.run b q _ (Nat.le_refl _)).2.1,Bool.and_eq_true,decide_eq_true_eq]

theorem terminal.edit (b : Nat) (q : Bool) :
    let i := (200:Int)+finish (width b)
    terminal b q i=q ∧ ∀ a≠i, terminal b q a=terminal b false a := by
  let n := width b
  let i := (200:Int)+finish n
  have high : src n≤i := by unfold src line i;omega
  refine ⟨?_,?_⟩
  · rw [terminal,mount.upper _ _ _ _ high,
      show (200:Int)+finish (width b)-src (width b)+ -16*width b=0 by unfold src line;omega]
    exact (infinite.patch b q).2.2.2
  intro a ne
  by_cases lo : a<src n
  · apply mount.lower n _ a lo
    intro r _ hi
    exact (infinite.patch b q).2.2.1 r (by unfold n at *;omega)
  have hi : src n≤a := by omega
  rw [terminal,terminal,mount.upper _ _ _ _ hi,mount.upper _ _ _ _ hi]
  exact (infinite.patch b q).2.2.1 _ (by unfold n src line;omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm
