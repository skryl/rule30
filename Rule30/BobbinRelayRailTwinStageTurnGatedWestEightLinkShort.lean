import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkDelay

/-!
A shorter literal packet with just four variable sites. Instead of
aligning at the first period, go back one turn modulo the period.
Three forward turns from the known phase at index 2 determine this
packet. This is a property of the original launch cells.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Short
open Plan.Packed

set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 18000000

def ops (u v z : Bool) := [first u,second v,last z]

def literal (u v z : Bool) (i : Nat) :=
  match i with
  | 8 => u
  | 17 => v
  | 21 => !v
  | 26 => z
  | _ => (0x25aa59 : Nat).testBit i

def pre (u v z : Bool) (i : Nat) :=
  if i<27 then cell (ops u v z) 2 (26-i) else stock (111-i)

def block (u v z : Bool) := pack (pre u v z) 75

theorem generate : ∀(u v z : Bool) (i : Fin 27),
    (evolve (block u v z) 24).testBit i.val=literal u v z (26-i.val) := by
  decide +kernel

def gap (d : Nat) := period 27*(d+1)-1

theorem count (d : Nat) : gap d+1=period 27*(d+1) := by
  have a : 0<period 27 := by rw [periodBound];decide
  rw [gap,Nat.mul_succ]
  omega

theorem long (d : Nat) : d+65<gap d := by
  have a : 67≤period 27 := by rw [periodBound];decide
  have h := Nat.mul_le_mul_right (d+1) a
  have b := count d
  omega

theorem phase (d : Nat) : (gap d+3)%67=2 := by
  have a := count d
  rw [periodBound,Nat.mul_assoc] at a
  omega

variable (d : Nat) (u v z : Bool)

def source := launchWord (delay (gap d+3) (ops u v z)) 0
def origin : Int := -9*(↑(gap d):Int)-54

theorem initial (i : Nat) (hi : i<75) :
    (block u v z).testBit i=source d u v z (origin d+↑i) := by
  have g := long d
  rw [block,pack_bit,decide_eq_true hi,Bool.true_and,source,launchWord,load,origin,
    if_pos (by omega),show ((-1:Int)-(-9*↑(gap d)-54+↑i)).toNat=9*(gap d+3)+26-i by omega]
  change pre _ _ _ _=row (gap d+3) _ _
  by_cases a : i<27
  · rw [pre,if_pos a,show 9*(gap d+3)+26-i=9*(gap d+3)+(26-i) by omega]
    change _=cell _ _ _
    rw [show gap d+3=2+period 27*(d+1) by have h := count d;omega,
      travel _ _ _ _ (by omega)]
  rw [regular _ _ _ (by omega),pre,if_neg a,stock,stock]
  have b := phase d
  congr 1
  omega

theorem advance :
    Ready (Rule30.run (source d u v z) 24) (-3) (delay (gap d) (ops u v z)) := by
  have h : Ready (source d u v z) 0 (delay (gap d+3) (ops u v z)) := ready _ _
  rw [next,next,next] at h
  have e := consume (consume (consume h))
  rw [←Rule30.run_add,←Rule30.run_add] at e
  exact e

theorem arrived (i : Nat) (hi : i<27) :
    cell (ops u v z) (gap d) i=literal u v z i := by
  have h := clock _ _ _ _ (initial d u v z) 24 (26-i) (by omega)
  have a := generate u v z ⟨26-i,by omega⟩
  dsimp only at a
  rw [show 26-(26-i)=i by omega] at a
  rw [origin,show -9*(↑(gap d):Int)-54+↑(26-i:Nat)+↑(24:Nat)= -3-1-↑(9*gap d+i:Nat)
      by omega,advance d u v z] at h
  exact h.symm.trans a

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Short
