import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkShortLoop
import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkSend

/-!
For a period-67 spacer and any eastern input the last waiting
command prepares an instruction that reads the two operands.
The result has an independent third input for the output polarity.
No sites west of the 27-cell block enter any of these claims.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Short

set_option Elab.async false
set_option maxHeartbeats 4000000

variable (d : Nat) (u v z : Bool) (w : Nat)

def Input (x : Row) :=
  (∀i : Nat,i<9*distance d → x (-1-↑i)=stock i) ∧
  (∀i : Nat,i<27 → x (-1-9*↑(distance d)-↑i)=literal u v z i)

def board : Row := fun i =>
  if i<0 then
    let j := (-1-i).toNat
    if 9*distance d≤j ∧ j<9*distance d+27 then literal u v z (j-9*distance d) else stock j
  else w.testBit i.toNat

theorem readyBoard : Input d u v z (board d u v z w) := by
  constructor
  · intro i h
    rw [board,if_pos (by omega)]
    simp [show ((-1:Int)-(-1-↑i)).toNat=i by omega,h]
    omega
  intro i h
  rw [board,if_pos (by omega)]
  simp only [show ((-1:Int)-(-1-9*↑(distance d)-↑i)).toNat=9*distance d+i by omega,
    if_pos (show 9*distance d≤9*distance d+i ∧ 9*distance d+i<9*distance d+27 by omega)]
  rw [Nat.add_sub_cancel_left]

theorem ends :
    East (board d u v z w) 0 w ∧
    ∀i : Nat,9*distance d+27≤i → board d u v z w (-1-↑i)=stock i := by
  constructor
  · intro i
    rw [board,if_neg (by omega)]
    congr 1
    omega
  intro i h
  rw [board,if_pos (by omega)]
  simp only [show ((-1:Int)-(-1-↑i)).toNat=i by omega,if_neg (show
    ¬(9*distance d≤i ∧ i<9*distance d+27) by omega)]

variable {d u v z w} {x : Row}

theorem sameWest (a : Input d u v z x) (e : East x 0 w)
    (i : Int) (l : -9*↑(distance d)-27≤i) :
    x i=launchWord (delay (distance d) (ops u v z)) w i := by
  by_cases h : i<0
  · let j := (-1-i).toNat
    rw [launchWord,load,if_pos h]
    change x i=row (distance d) (ops u v z) j
    by_cases m : j<9*distance d
    · rw [regular _ _ _ m]
      exact (show i= -1-↑j by unfold j;omega) ▸ a.1 j m
    let k := j-9*distance d
    have b : k<27 := by unfold k j;omega
    have t := exactBlock d u v z k b
    rw [cell,show 9*distance d+k=j by unfold k;omega] at t
    rw [t,show i= -1-9*↑(distance d)-↑k by unfold k j;omega]
    exact a.2 k b
  have p := launchData (delay (distance d) (ops u v z)) w i.toNat
  have r := e i.toNat
  rw [show (0:Int)+↑i.toNat=i by omega] at p r
  exact r.trans p.symm

theorem delivered (a : Input d u v z x) (e : East x 0 w) :
    Arrive x (distance d-1) u v z := by
  have h : d+65<distance d := by unfold distance;omega
  have m (t j : Nat) (l : t≤distance d+3) :
      pin x t j=pin (launchWord (delay (distance d) (ops u v z)) w) t j :=
    eastCone (sameWest a e) _ _ (by omega)
  let p := List.replicate (distance d-1) eight
  have r := Link.run p [] w u v z
  rw [List.append_nil,show p.length=distance d-1 by simp [p]] at r
  have f : delay (distance d) (ops u v z)=p++packet u v z := by
    change _=List.replicate (distance d-1) eight ++ ([eight]++ops u v z)
    rw [←List.append_assoc,show [eight]=List.replicate 1 eight by rfl,
      List.replicate_append_replicate,Nat.sub_add_cancel (by omega)]
    rfl
  rw [←f] at r
  rw [Arrive,m _ _ (by omega),m _ _ (by omega),m _ _ (by omega),m _ _ (by omega)]
  exact r

theorem running (a : Input d u v z x) (e : East x 0 w) (k i : Nat) (l : k≤distance d) :
    pin x k i=(compute (List.replicate k eight) w).testBit i := by
  have m : pin x k i=pin (launchWord (delay (distance d) (ops u v z)) w) k i :=
    eastCone (sameWest a e) _ _ (by omega)
  have h := atPin (List.replicate k eight)
    (List.replicate (distance d-k) eight ++ ops u v z) w i
  rw [List.length_replicate,←List.append_assoc,List.replicate_append_replicate,
    Nat.add_sub_of_le l] at h
  exact m.trans h

theorem firing (d : Nat) (u v z : Bool) (w : Nat) :
    let x := board d u v z w
    pin x (distance d+1) 0=u ∧ pin x (distance d+2) 0=v ∧ pin x (distance d+2) 3=(!u) ∧
    pin x (distance d+3) 0=((u && v) ^^ z) := by
  have a := delivered (readyBoard d u v z w) (ends d u v z w).1
  have h : d+65<distance d := by unfold distance;omega
  rwa [Arrive,show distance d-1+2=distance d+1 by omega,
    show distance d-1+3=distance d+2 by omega,show distance d-1+4=distance d+3 by omega] at a

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Short
