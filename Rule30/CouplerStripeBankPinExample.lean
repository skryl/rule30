import Rule30.CouplerStripeBankPinLaunch

/-! Three consecutive data-dependent writes. A compact stride works for both input orders, including ties. No step includes an externally injected cell or a precomputed result. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Pin

def one : Bits := (true,false)
def rest : List Bits := [(true,true),(true,true)]

set_option maxHeartbeats 4500000 in
theorem packed : Weft.literal (tape one rest) (span rest)=0x6000000077 := by decide +kernel

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 40000 in
theorem short : Weft.Cycle (tape one rest) (span rest) 13 := by
  apply Weft.compact (by decide)
  rw [packed]
  decide +kernel

private theorem triple (x : Row) (u : Nat) (c : Bool) (g : Loaded (ray x u) (step one c) rest) :
    run x u (↑u+8)=c ∧ run x (u+16) (↑u-8)=(!c) ∧ run x (u+18) (↑u-10)=c := by
  have r := physical _ _ [(true,true)] [(true,true)] _ g
  have s := physical _ _ rest [] _ g
  have w (c : Bool) :
      (step one c).2=c ∧ (compute (step one c) [(true,true)]).2= !c ∧
      (compute (step one c) rest).2=c := by cases c <;> decide +kernel
  have e : elapsed [(true,true)] [(true,true)]=16 := by decide +kernel
  have f : elapsed rest []=18 := by decide +kernel
  dsimp only at r s
  have m := w c
  have y := r.1.trans m.2.1
  have z := s.1.trans m.2.2
  rw [e,show (↑u:Int)-↑(16:Nat)+8=↑u-8 by omega] at y
  rw [f,show (↑u:Int)-↑(18:Nat)+8=↑u-10 by omega] at z
  refine ⟨?_,y,z⟩
  rw [Int.add_comm _ 8]
  exact g.digits.2.trans m.1

theorem three (a b : Nat) :
    let u := endAt 13 a b
    let x := machine 13 a b one rest
    let c := test a b
    (∀j<u,run x j (↑j+11)=true ↔ j+1=u) ∧
    run x u (↑u+8)=c ∧ run x (u+16) (↑u-8)=(!c) ∧ run x (u+18) (↑u-10)=c :=
  ⟨reported short a b,triple _ _ _ (changed short a b)⟩

end Pin

end Rule30.WriteChain.Bank
