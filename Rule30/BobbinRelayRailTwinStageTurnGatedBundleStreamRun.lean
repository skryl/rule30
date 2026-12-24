import Rule30.BobbinRelayRailTwinStageTurnGatedBundleStreamCard0
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleStreamCard1
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleStreamCard2
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleStreamCard3
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleStreamCard4

/-!
One command selected by the live rear register, then any legal prefix
of the original five-command program. No reload occurs between them.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def choice (j : Nat) : Order := if j=0 then 2 else 0

def Correct (i j : Nat) (f : Script) (v : Nat → Registers) (k : Nat) : Prop :=
  executes (choice j) (i,j) (v 0) ∧
  ∀r<k,executes (f r) (v r) (v (r+1))

def stock (f : Script) := layout (load f)
def cut (n k : Nat) := n+3002+2619*k

variable {x : Tape} {n B i j k : Nat} {a : Bool} {f : Script} {v : Nat → Registers}

theorem selected (i j : Nat) (r : Registers) :
    executes (choice j) (i,j) r ↔
      Rear.cost j≤i ∧ r=(i-Rear.cost j,j) := by
  rcases r with ⟨r,s⟩
  cases j <;> simp [executes,choice,Rear.cost] <;> omega

theorem account (h : Correct i j f v k) :
    i-Rear.cost j+total alpha f k=118*k+(v k).1 ∧
    j+total Twin.delta f k=21*k+(v k).2 := by
  induction k with
  | zero =>
    rw [((selected i j _).mp h.1).2]
    simp [total]
  | succ k ih =>
    obtain ⟨u,t⟩ := ih ⟨h.1,fun r z => h.2 r (by omega)⟩
    obtain ⟨a,b⟩ := transferCounts (h.2 k (by omega))
    rw [total,total]
    omega

private theorem record (d : drop x (n+3002)=load f) (k : Nat) :
    Window x (cut n k) 2619 (Twin.word (f k)) := by
  intro r l
  rw [cut,Nat.add_assoc]
  change drop x (n+3002) (2619*k+r)=_
  rw [d,load,show (2619*k+r)/2619=k by omega,show (2619*k+r)%2619=r by omega]

theorem next (i : Order) : ReadyRecord i := by
  have e : ∀j : Order,j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide
  rcases e i with rfl|rfl|rfl|rfl|rfl
  · exact @card0
  · exact @card1
  · exact @card2
  · exact @card3
  exact @card4

theorem visit (p : Reread.Ready x n (B+i) j a (stock f)) (k : Nat) :
    Ahead (steps x 28) (cut n k) (B+137+credit i j+total alpha f k) ∧
    At (steps x 28) (cut n k) (Short.line (35+j+total Twin.delta f k)) := by
  obtain ⟨u,b,d⟩ := transfer p
  induction k with
  | zero => exact ⟨u,trim b⟩
  | succ k ih =>
    have t := ih.2
    rw [show 35+j+total Twin.delta f k=34+j+total Twin.delta f k+1 by omega] at t
    have e := next (f k) (by unfold cut;omega) ih.1 t (record d k)
    rw [show cut n (k+1)=cut n k+2619 by unfold cut;omega,total,total,
      ←Nat.add_assoc (B+137+credit i j),show 35+j+(total Twin.delta f k+Twin.delta (f k))=
        34+j+total Twin.delta f k+1+Twin.delta (f k) by omega]
    exact ⟨e.1,regularEnd e.2⟩

theorem program (p : Reread.Ready x n (B+i) j a (stock f)) (h : Correct i j f v k) :
    Ahead (steps x 28) (cut n k) (B+138+118*k+(v k).1) ∧
    At (steps x 28) (cut n k) (Short.line (35+21*k+(v k).2)) := by
  have a := ((selected _ _ _).mp h.1).1
  obtain ⟨u,t⟩ := account h
  have e : B+137+credit i j=B+138+(i-Rear.cost j) := by
    cases j <;> simp [credit,Rear.cost] at a ⊢ <;> omega
  rw [show B+138+118*k+(v k).1=B+137+credit i j+total alpha f k by omega,
    show 35+21*k+(v k).2=35+j+total Twin.delta f k by omega]
  exact visit p k

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
