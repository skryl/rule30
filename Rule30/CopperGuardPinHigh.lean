import Rule30.CopperGuardPinTest

/-! The high branch also excludes reuse. After tick sixteen the
western limit in the statement moves with the outgoing wave. -/
namespace Rule30.Copper.GuardPin
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000


set_option maxHeartbeats 6000000 in
theorem launching : ∀j : Fin 15,Excluded 10 (83+39*↑(j.val+1:Nat)) 10
    (Pin.mask true (j.val+1)) := by decide +kernel

set_option maxHeartbeats 7000000 in
theorem moving : ∀j : Fin 26,Excluded 10 (phase j.val) 5
    (flight j.val) := by decide +kernel

variable {x : Row} {s A B : Int} {t : Nat}

theorem opened (h : Pin.Port x A) (a : x A=true) :
    Wave (run x 16) (A-6) 6 := by
  have d := Pin.follow h a (t:=16) (by decide)
  have z : ∀i : Fin 1024,(Pin.mask true 16).testBit i.val=true →
      (flight 6).testBit (i.val%32)=true := by decide +kernel
  rw [Wave,show center (A-6) 6=A-9 by unfold center;omega]
  refine ⟨d.1.phase (by decide),?_⟩
  have v := z ⟨_,short (run x 16) (A-9) 10⟩ d.2
  rwa [show word (run x 16) (A-9) 10%32=word (run x 16) (A-9) 5 from
    Port.shrink _ _ 10 5 (by decide)] at v

theorem high (h : Pin.Port x A) (a : x A=true) (l : 0<t)
    (u : s≤A-19-↑((t-16)/2)) :
    ¬Strip (run x t) s B := by
  by_cases r : t<16
  · have f := Pin.follow h a (t:=t) (by simp [Pin.delay];omega)
    have w := launching ⟨t-1,by omega⟩
    dsimp only at w
    rw [Nat.sub_add_cancel l] at w
    exact exclude f w (by omega)
  have f := (opened h a).run (t-16)
  rw [←run_add,show 16+(t-16)=t by omega] at f
  have g := Band.phase f (modulo _)
  exact exclude g (moving ⟨(6+(t-16))%26, by omega⟩) (by unfold center;omega)

end Rule30.Copper.GuardPin
