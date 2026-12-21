import Rule30.TrackSpoolSpindlePortalShadeLatchRotorOddChoice
import Rule30.BobbinRelayRailTwinStageRaceGuardStable

/-!
A 60-ray patch with fixed exteriors gives autonomous control forever.
The period is stated in increasing ray order. The two later readings
are at positions moving west by two sites every four ticks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 7500
set_option maxHeartbeats 35000000

namespace Shade.Latch.Rotor.Odd

def field := Repeat.unscan history.reverse wall
def period := Stage.periodic 16 (0xa8ff:Nat).testBit

theorem loop : drop field 43=drop field 27 := by
  have e : walk history.reverse wall 43=walk history.reverse wall 27 := by decide +kernel
  have d : drop wall 43=drop wall 27 := by
    funext i
    rw [drop,drop,wall,ring,ring,show (43+i)%4=(27+i)%4 by omega]
  rw [field,Race.Guard.Stable.after,Race.Guard.Stable.after,e,d]

theorem literal : ∀i : Fin 16,field (27+i.val)=period i.val := by
  have e : ∀i : Fin 16,
      Repeat.unscan (walk history.reverse wall (27+i.val)) (drop wall (27+i.val)) 0=
      period i.val := by decide +kernel
  intro i
  change drop field (27+i.val) 0=_
  rw [field,Race.Guard.Stable.after]
  exact e i

theorem complete : drop field 27=period := by
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<16
    · exact literal ⟨i,h⟩
    have e := congrFun loop (i-16)
    rw [drop,show 43+(i-16)=27+i by omega] at e
    rw [drop,e,ih (i-16) (by omega),period,Stage.periodic,Stage.periodic,
      show (i-16)%16=i%16 by omega]

theorem exterior (a b c : Bool) : drop (seed a b c wall) 60=period := by
  rw [seed,show 60=2+(9+(22+27)) by rfl,Rec.split,Rec.tail,join,Rec.split,Rec.tail,
    choose,plate,Rec.split,Rec.tail]
  exact complete

theorem observe (a b c : Bool) (k : Nat) :
    let p : Int := -9-2*↑k
    let y := RingScan.row (seed a b c wall)
    Rule30.run y (15+4*k) p=data (a ^^ c) (b ^^ c) k ∧
    Rule30.run y (15+4*k) (p-4)=(b ^^ c) := by
  have h := (Stage.unpack (running a b c k)).1
  have u := h 0 (by decide)
  have v := h 4 (by decide)
  rw [show ∀r s,(word (pair r s)).testBit 0=r by intro r s;cases r <;> cases s <;> rfl,
    ←run_eq,atTime,Cascade.frame] at u
  rw [show ∀r s,(word (pair r s)).testBit 4=s by intro r s;cases r <;> cases s <;> rfl,
    ←run_eq,atTime,Cascade.frame] at v
  dsimp only
  rw [show -9-2*(↑k:Int)=0+↑(15+4*k:Nat)-↑(24+6*k+0:Nat) by omega,
    show (0:Int)+↑(15+4*k:Nat)-↑(24+6*k+0:Nat)-4=
      0+↑(15+4*k:Nat)-↑(24+6*k+4:Nat) by omega]
  exact ⟨u,v⟩

end Shade.Latch.Rotor.Odd
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
