import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLink

/-!
Packet delivery on one unmodified orbit after arbitrary earlier
commands, with any finite continuation and whole-register retention.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 3800000

def pin (x : Row) (t i : Nat) := Rule30.run x (8*t) (0-↑t+↑i)

def Arrive (x : Row) (k : Nat) (u v z : Bool) :=
  pin x (k+2) 0=u ∧ pin x (k+3) 0=v ∧ pin x (k+3) 3=(!u) ∧
  pin x (k+4) 0=((u && v) ^^ z)

variable (p q : List Op) (w : Nat) (u v z : Bool)

theorem append (p q : List Op) (w : Nat) : compute (p++q) w=compute q (compute p w) := by
  induction p generalizing w with
  | nil => rfl
  | cons a p ih => exact ih _

theorem atPin (i : Nat) : pin (launchWord (p++q) w) p.length i=(compute p w).testBit i :=
  (before p q w).2 i

theorem run : Arrive (launchWord (p++(packet u v z++q)) w) p.length u v z := by
  let f := [eight,first u]
  let g := [eight,first u,second v]
  have a := atPin (p++f) (second v::last z::q) w 0
  have b (i : Nat) := atPin (p++g) (last z::q) w i
  have d := (operating (p++g) q w (last z)).2.1
  rw [List.append_assoc,List.length_append,append,show f.length=2 by rfl] at a
  rw [List.append_assoc,List.length_append,append,show g.length=3 by rfl,
    show p.length+3+1=p.length+4 by omega,site] at d
  have r (i : Nat) := b i
  simp only [List.append_assoc,List.length_append,append,show g.length=3 by rfl] at r
  refine ⟨a.trans (holds _ _),(r 0).trans (pins _ _ _).1,(r 3).trans (pins _ _ _).2,?_⟩
  rw [pin,show (↑(0:Nat):Int)=0 by rfl,Int.add_zero]
  exact d.trans ((show call (last z) (right (compute p w) u v)=
    call (last z) (right (compute p w) u v%256) by rw [call,call,Nat.mod_mod]).trans (gate _ _ _ _))

theorem every (cs : List Op) :
    let x := launchWord cs w
    (∀p q u v z,cs=p++(packet u v z++q) → Arrive x p.length u v z) ∧
    (∀i : Nat,x (↑i)=w.testBit i) ∧
    (∀i≤(-6:Int)-545*↑cs.length,x i=band 0 i) ∧
    ∀k : Nat,Holds (Rule30.run x (8*(cs.length+k)))
      (0-↑(cs.length+k:Nat)) (history (compute cs w) k) := by
  refine ⟨?_,exactPatch cs w⟩
  intro p q u v z e
  rw [e]
  exact run _ _ _ _ _ _

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link
