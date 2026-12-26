import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkTripleLoop

/-! A west packet with six literals and pure period 67 elsewhere. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 5100000

def literal (u v e : Bool) (i : Nat) :=
  match i with
  | 8 | 12 | 14 => !u
  | 17 => v
  | 27 | 28 => e
  | _ => (0x4d5df09 : Nat).testBit i
def board (d : Nat) (u v e : Bool) (w : Nat) : Row := fun i =>
  if i<0 then
    let j := (-1-i).toNat
    if 9*distance d≤j ∧ j<9*distance d+29 then literal u v e (j-9*distance d) else stock j
  else w.testBit i.toNat

variable (d : Nat) (u v e : Bool) (w : Nat)
theorem ends :
    East (board d u v e w) 0 w ∧
    ∀i : Nat,9*distance d+29≤i → board d u v e w (-1-↑i)=stock i := by
  constructor
  · intro i
    rw [board,if_neg (by omega)]
    congr 1
    omega
  intro i h
  rw [board,if_pos (by omega)]
  simp only [show ((-1:Int)-(-1-↑i)).toNat=i by omega,if_neg (show
    ¬(9*distance d≤i ∧ i<9*distance d+29) by omega)]

theorem launch : At (board d u v e w) 0 (distance d) bundle (Short.lane u v e) := by
  have p : ∀(u v e : Bool) (i : Fin 29),
      bit 256 bundle i.val (Short.lane u v e)=literal u v e (28-i.val) := by decide +kernel
  intro i h
  rw [Rule30.run,board,if_pos (by omega)]
  simp only [show ((-1:Int)-(-↑(0:Nat)-9*↑(distance d)-29+↑i)).toNat=
    9*distance d+(28-i) by omega,if_pos (show
    9*distance d≤9*distance d+(28-i) ∧ 9*distance d+(28-i)<9*distance d+29 by omega),
    Nat.add_sub_cancel_left]
  exact p _ _ _ ⟨i,h⟩

theorem control (t n : Nat) (h : t+n=distance d) :
    (∀i : Nat,i<9*n → Rule30.run (board d u v e w) (8*t) (-↑t-1-↑i)=stock i) ∧
    East (Rule30.run (board d u v e w) (8*t)) (-↑t) (compute (List.replicate t eight) w) := by
  let ds := delay (distance d) []
  have a (i : Int) (l : -9*↑(distance d)≤i) :
      board d u v e w i=launchWord ds w i := by
    by_cases b : i<0
    · rw [board,launchWord,load,if_pos b,if_pos b]
      simp only [if_neg (show ¬(9*distance d≤(-1-i).toNat ∧ (-1-i).toNat<9*distance d+29)
        by omega)]
      exact (regular [] (distance d) _ (by omega)).symm
    rw [board,launchWord,load,seed,if_neg b,if_neg b,if_neg b]
  have f := before (List.replicate t eight) (delay n []) w
  dsimp only at f
  rw [List.length_replicate,delay,←List.append_assoc,List.replicate_append_replicate,h] at f
  constructor
  · intro i l
    rw [eastCone a _ _ (by omega),show -↑t-1-↑i=(0:Int)-↑t-1-↑i by omega]
    exact (f.1 i).trans (regular [] n i l)
  intro i
  rw [eastCone a _ _ (by omega),show -↑t+↑i=(0:Int)-↑t+↑i by omega]
  exact f.2 i

theorem stockRun : Stock (board d u v e w) (distance d) :=
  fun t n h => (control d u v e w t n h).1

theorem meet : At (board d u v e w) (distance d-1) 1 stop (Short.lane u v e+248) :=
  arrival d (stockRun _ _ _ _ _) (launch _ _ _ _ _) (Short.lanes _ _ _)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple
