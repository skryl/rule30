import Rule30.DoubleTapeDispatchSwitch
import Rule30.TwoFiveGuardedPeriodic

/-! Prescribe an arbitrary next lower tape while reserving a
possibly nonempty part of the current packet. The next tape need
not know any packet material beyond that reserved prefix. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop
open Ruler
open Routing Routing.Op
open Two.Feedback.Five
set_option Elab.async false

def load (v t w : Nat) (target : Row) :=
  shift ((⟨t,2*t,v,t⟩ : Op).load target) ((w:Int)-2*t)

private theorem safe (v t : Nat) : (⟨t,2*t,v,t⟩ : Op).Safe := by
  refine ⟨Nat.le_refl _,Nat.le_refl _,?_⟩
  intro i j
  simp [Op.guard,Packet.agree,Op.reach,Rule30.Plan.Packed.ones]

variable {x y : Row} {v t w k : Nat}

theorem load.pins (v t w : Nat) (lt : w≤2*t) (h : Pins x k y) :
    Pins (load v t w x) (w+k) (load v t w y) := by
  intro i lo hi
  have a := preserve (safe v t) h
  apply a
  · change -↑(2*t+k:Nat)≤i+(↑w-2*t)
    omega
  omega

theorem load.start (a : LeftEq x (load v t w y)) (lt : w≤2*t) :
    Fits x (-w) w v := by
  intro i hi
  have g := (Routing.Op.ready (safe v t) y).1 i (by change i<2*t;omega)
  change v.testBit i=(⟨t,2*t,v,t⟩ : Op).load y (-↑(2*t:Nat)+i) at g
  rw [a _ (by omega),load,shift,show -(w:Int)+↑i+(↑w-2*t)= -↑(2*t:Nat)+i by omega,g]

theorem load.endTape (a : LeftEq x (load v t w y))
    (f : Fits x (-w) (2*t) v) : LeftEq (Guarded.after x t w) y := by
  let z := shift x (2*t-(w:Int))
  let u : Op := ⟨t,2*t,v,t⟩
  have l : LeftEq z (u.load y) := by
    intro j hj
    unfold z shift
    by_cases low : j+(2*↑t-(w:Int))<0
    · rw [a _ low,load,shift,show j+(2*↑t-↑w)+(↑w-2*t)=j by omega]
    let i := (j+2*t).toNat
    have hi : i<2*t := by unfold i;omega
    have p := (Routing.Op.ready (safe v t) y).1 i hi
    change v.testBit i=u.load y (-↑(2*t:Nat)+i) at p
    rw [show j+(2*↑t-↑w)= -↑w+↑i by unfold i;omega,f _ hi,p,
      show -↑(2*t:Nat)+↑i=j by unfold i;omega]
  intro i hi
  have e := (readied (safe v t) l).2 i hi
  change run z t (i+t-↑(2*t:Nat))=y i at e
  rw [show i+t-↑(2*t:Nat)=i-↑(2*t:Nat)+t by omega] at e
  change frame z t (i-↑(2*t:Nat))=y i at e
  rw [show z=shift x (2*t-(w:Int)) by rfl,move,shift,
    show i-↑(2*t:Nat)+(2*↑t-↑w)=i+ -↑w by omega] at e
  exact e

theorem load.full (a : LeftEq x (load v t (2*t) y)) :
    Fits x (-↑(2*t:Nat)) (2*t) v ∧ LeftEq (Guarded.after x t (2*t)) y := by
  have h := start a (Nat.le_refl _)
  exact ⟨h,endTape a h⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop
