import Rule30.CouplerInterruptParity

/-! The four-cycle condition is sharp. Both bits can be low in
successive samples of an ordinary three-cycle continuation. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Interrupt
open CanalClimb

def exceptionWord : Nat :=
  0x6259ce6a005b1bcda8c90e9efeca10cf1da626311de7649b9b999fa9e3c6300bc1667924a00f74d2cc42d82b61b72ef0f0976583e1352db3117866bfd8a529c

def exceptionRow : Row := lay 0 0 exceptionWord

set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

theorem three : Installed exceptionRow 0 3 := by
  have q : inspect (fun _ z => z%2^462==ending false) 48 0 exceptionWord=true :=
    by decide +kernel
  obtain ⟨h,y,e,r⟩ := inspected q 0
  have m : Has (run exceptionRow 48) (0+1) 462 (ending false) := by
    intro i hi
    rw [exceptionRow,r,upper,←beq_iff_eq.mp e,Nat.testBit_mod_two_pow,
      decide_eq_true hi,Bool.true_and]
  have l := h.2.phase (u:=0+9) (by decide)
  have g := (MovingLink.Course.extend (p:=0) 9 l).mpr
  rw [show (0:Int)+41*↑(9:Nat)=369 by decide] at g
  have a : ∀ k : Fin 369, (ending false).testBit k.val=ground 0 (368-k.val) :=
    by decide +kernel
  have b : ∀ k : Fin 93, (ending false).testBit (369+k.val)=(stage 0).word.testBit k.val :=
    by decide +kernel
  rw [Installed,show (0:Int)+123*↑(3:Nat)=369 by decide,show 16*3=48 by decide]
  refine ⟨g fun i => (m i.val (by omega)).symm.trans (a i),?_⟩
  intro i hi
  change i<93 at hi
  rw [show (369:Int)+1+↑i=0+1+↑(369+i:Nat) by omega]
  exact (b ⟨i,hi⟩).symm.trans (m _ (by omega))

theorem repeated :
    sample exceptionRow 0 0=false ∧ sample exceptionRow 0 1=false := by
  constructor
  · rw [sample,show 16*0=0 by decide,run,
      show (0:Int)+123*↑(0:Nat)+108=0+1+↑(107:Nat) by decide,exceptionRow,upper]
    decide +kernel
  have q : inspect (fun _ z => !z.testBit 230) 16 0 exceptionWord=true := by decide +kernel
  obtain ⟨_,y,e,r⟩ := inspected q 0
  rw [sample,show 16*1=16 by decide,
    show (0:Int)+123*↑(1:Nat)+108=0+1+↑(230:Nat) by decide,exceptionRow,r,upper]
  simpa using e

theorem criterion {x : Row} {d : Int} {n k : Nat} (h : Installed x d n)
    (u : k+3≤n) (v : Bool) (j : Nat) :
    let b := d+123*↑k
    let y := select (run x (16*k)) b v
    (First y (b-41*↑j) (401+129*j) ∧ Pulse (run y (401+129*j)) (b-41*↑j)) ↔
      (if k%2=0 then x (d+108) else !x (d+108))=v := by
  rw [←parity h u]
  exact (two_remain h (k:=k) (by omega)).read v j

end Interrupt
end Rule30.Coupler
