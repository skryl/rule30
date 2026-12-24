import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainLoad

/-!
The highest-degree coefficient follows Pascal's recurrence modulo two.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def sense (X : Seeds) (H : Int) (p : Tape) (j t : Nat) : Table :=
  fun u v z => Rule30.run (edit (X u v) H z p j) t (↑t+line H j)

def mid (X : Seeds) (H : Int) (p : Tape) (j t : Nat) : Table :=
  fun u v z => Rule30.run (edit (X u v) H z p (j+1)) t (↑t+(line H j-1))

def update (X : Seeds) (H : Int) (p : Tape) (j t : Nat) : Table :=
  fun u v z => mid X H p j t u v z || sense X H p j t u v z

variable (X : Seeds) (H : Int) (p : Tape) (j t : Nat)

theorem transfer : sense X H p (j+1) (t+1)=
    fun u v z => sense X H p (j+1) t u v z ^^ update X H p j t u v z := by
  funext u v z
  unfold update mid sense
  rw [Rule30.run,Rule30.step,localRule,
    show ↑(t+1 : Nat)+line H (j+1)-1=↑t+line H (j+1) by omega,
    show ↑(t+1 : Nat)+line H (j+1)+1=↑t+line H j by unfold line; omega,
    show ↑(t+1 : Nat)+line H (j+1)=↑t+(line H j-1) by unfold line; omega,
    stable _ _ _ _ (Nat.le_succ j) _ _ (Int.le_refl _)]

theorem middle (u v : Bool) (z : Tape) :
    mid X H p j t u v z=
      (Rule30.run (edit (X u v) H z p j) t (↑t+(line H j-1)) ^^ z j) := by
  unfold mid
  rw [edit,(invert _ _ _ _).2 _ (by unfold line;omega),(invert _ _ _ _).1]

theorem difference : diff (update X H p j t) j=fun u v z => !(sense X H p j t u v z) := by
  funext u v z
  have f (b : Bool) :
      edit (X u v) H (setBit z j b) p j=edit (X u v) H z p j :=
    samePrefix _ _ (fun i d => by simp only [setBit,if_neg (show i≠j by omega)]) (fun _ _ => rfl)
  have r (a b : Bool) : (((a ^^ false) || b) ^^ ((a ^^ true) || b))=(!b) := by
    cases a <;> cases b <;> rfl
  unfold diff update
  rw [middle,middle]
  unfold sense
  rw [f,f]
  simp only [setBit,if_true]
  exact r _ _

def score (X : Seeds) (H : Int) (p : Tape) (j t : Nat) :=
  top j (sense X H p j t)

theorem generated : top (j+1) (update X H p j t)=score X H p j t := by
  rw [top,difference,top_not,score]

theorem recurrence : score X H p (j+1) (t+1)=
    (score X H p (j+1) t ^^ score X H p j t) := by
  rw [score,transfer,top_xor,generated]
  rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
