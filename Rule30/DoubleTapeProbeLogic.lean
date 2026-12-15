import Rule30.DoubleTapeProbePanel

/-! A literal three-bit nonlinear gate every eight openings. The
three inputs may be set independently. All helper cells between
them return to their original values. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Panel
open Ruler
set_option Elab.async false

def mid (u v : Bool) := v ^^ !u
def high (u v w : Bool) := w ^^ (!u || v)
def replace (x : Row) (u v w : Bool) : Row := fun j =>
  if j= -12 then u else if j= -16 then v else if j= -17 then w else x j

variable {x y : Row} {u v w : Bool} {n : Nat}

private theorem cycle (a : Nat) (j : Int) (lo : -17≤j) :
    age (a+64) j=age a j := by
  have t : tap 3<tap 2 := rays.lower 2
  rw [tap.concrete.2.2] at t
  exact (toggle a 3).2 _ (by omega)

private theorem index.step (u v w : Bool) (j : Int) (lo : -17≤j) :
    age (index u v w+8) j=age (index (!u) (mid u v) (high u v w)) j := by
  have turn : ∀ a b c,
      index a b c+8=index (!a) (mid a b) (high a b c) ∨
      index a b c+8=index (!a) (mid a b) (high a b c)+64 := by decide +kernel
  rcases turn u v w with e|e
  · rw [e]
  rw [e,cycle _ _ lo]

theorem Ready.same (h : Ready x u v w n) (e : ∀ j≥(-17:Int), y j=x j) :
    Ready y u v w n :=
  ⟨h.1.same (fun _ _ => e _ (by omega)),fun i hi => (e _ (by omega)).trans (h.2 _ hi)⟩

theorem Ready.step (h : Ready x u v w (n+8)) :
    Ready (frame x 517120) (!u) (mid u v) (high u v w) n := by
  have le : 8≤n+8 := by omega
  have r := h.1.advance le
  rw [Nat.add_sub_cancel] at r
  refine ⟨r,?_⟩
  intro i hi
  have a : -17≤(-17:Int)+↑i := by omega
  rw [show 517120=duration 8 by rfl,
    h.1.west le _ (Nat.le_refl _) _ (by omega),Ruler.same h.now _ _ a,
    age.add,index.step _ _ _ _ a]
  exact pattern _ _ _ _ hi

theorem Ready.logic (h : Ready x u v w (n+8)) :
    let z := frame x 517120
    z (-12)= !x (-12) ∧ z (-16)=(x (-16) ^^ !x (-12)) ∧
      z (-17)=(x (-17) ^^ (!x (-12) || x (-16))) := by
  rw [h.read.1,h.read.2.1,h.read.2.2]
  exact h.step.read

theorem Ready.set (h : Ready x u v w n) (a b c : Bool) :
    Ready (replace x a b c) a b c n := by
  refine ⟨h.1.same (by intro j lo;simp [replace,show j≠ -12 by omega,
    show j≠ -16 by omega,show j≠ -17 by omega]),?_⟩
  have g : ∀ p q r : Bool, ∀ i : Fin 15,
      (bits p q r).testBit i.val=
      (if i.val=5 then p else if i.val=1 then q else if i.val=0 then r else
        (31320:Nat).testBit i.val) := by decide +kernel
  intro i hi
  rw [replace,h.2 i hi,g a b c ⟨i,hi⟩,g u v w ⟨i,hi⟩]
  dsimp only
  simp only [show ((-17:Int)+↑i= -12) ↔ i=5 by omega,
    show ((-17:Int)+↑i= -16) ↔ i=1 by omega,
    show ((-17:Int)+↑i= -17) ↔ i=0 by omega]
  split
  · rfl
  split
  · rfl
  split <;> rfl

theorem Ready.flipLow (h : Ready x u v w n) : Ready (flip x (-12)) (!u) v w n := by
  have e : flip x (-12)=replace x (!u) v w := by
    funext j
    by_cases a : j= -12
    · simp [a,flip,replace,h.read.1]
    by_cases b : j= -16
    · simp [b,flip,replace,h.read.2.1]
    by_cases c : j= -17
    · simp [c,flip,replace,h.read.2.2]
    simp [a,b,c,flip,replace]
  rw [e]
  exact h.set ..

theorem Ready.flipMid (h : Ready x u v w n) : Ready (flip x (-16)) u (!v) w n := by
  have e : flip x (-16)=replace x u (!v) w := by
    funext j
    by_cases a : j= -12
    · simp [a,flip,replace,h.read.1]
    by_cases b : j= -16
    · simp [b,flip,replace,h.read.2.1]
    by_cases c : j= -17
    · simp [c,flip,replace,h.read.2.2]
    simp [a,b,c,flip,replace]
  rw [e]
  exact h.set ..

theorem Ready.sensitive (h : Ready x u v w (n+8)) :
    let z := frame x 517120
    let r := frame (flip x (-12)) 517120
    let s := frame (flip x (-16)) 517120
    r (-16)= !z (-16) ∧ (r (-17)≠z (-17) ↔ v=false) ∧
      (s (-17)≠z (-17) ↔ u=true) := by
  dsimp only
  rw [h.step.read.2.1,h.step.read.2.2,h.flipLow.step.read.2.1,
    h.flipLow.step.read.2.2,h.flipMid.step.read.2.2]
  cases u <;> cases v <;> cases w <;> decide

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Panel
