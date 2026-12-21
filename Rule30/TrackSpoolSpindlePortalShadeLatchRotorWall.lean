import Rule30.TrackSpoolSpindlePortalShadeLatchRotorScript

/-!
A period-four western exterior transports the full eight-state
register indefinitely. In ordinary coordinates the frame advances
one site west per two ticks. No edits or post-launch wiring are
needed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Latch
variable {x s : Tape} {n i j k t l w d r : Nat} {a b : Bool} {v : Trace}
namespace Rotor
variable {q : Index} {g u : List Op} {z : List Bool}
open Grid.Revisit.ClockRail.Machine

def west (j : Nat) := decide (j%4=2)
def complement (j : Nat) := !west j

theorem lap (j : Nat) : west (j+4)=west j := by
  rw [west,west,Nat.add_mod_right]

theorem firstWall : fill hot (drop west 3)=complement := by
  funext j
  match j with
  | 0 | 1 => rfl
  | j+2 =>
    simp only [fill,push,drop,complement,west]
    have u : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
    rcases u with h|h|h|h <;> simp [Nat.add_mod,h]

theorem nextWall : fill hot complement=west := by
  funext j
  match j with
  | 0 | 1 => rfl
  | j+2 =>
    simp only [fill,push,complement,west]
    have u : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
    rcases u with h|h|h|h <;> simp [Nat.add_mod,h]

theorem loaded : west=Op.load .advance west := by
  have h : fillTrace Op.advance.history.reverse (drop west 3)=west :=
    by change fill hot (fill hot (drop west 3))=west;rw [firstWall,nextWall]
  have z := Repeat.unpacked Op.advance.history.reverse (drop west 3)
  rw [h] at z
  change west=Rec.concat (Nat.testBit 4) 3 (Repeat.unscan Op.advance.history.reverse west)
  rw [z]
  funext j
  rw [Rec.concat]
  split
  · match j with
    | 0 | 1 | 2 => rfl
    | j+3 => omega
  rw [drop,Nat.add_sub_of_le (by omega : 3≤j)]

def rotate (q : Index) : Nat → Index
  | 0 => q
  | k+1 => rotate q k+1

theorem phase (q : Index) (k : Nat) :
    (rotate q k).val=(q.val+k)%8 := by
  induction k with
  | zero => exact (Nat.mod_eq_of_lt q.isLt).symm
  | succ k ih =>
    rw [rotate,Fin.val_add,ih,show (1:Index).val=1 by rfl,
      Nat.mod_add_mod,Nat.add_assoc]

theorem endless (l : 2≤n) (h : drop x n=join q west) (k : Nat) :
    drop (steps x (2*k)) (n+3*k)=join (rotate q k) west := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [loaded] at ih
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc n,steps_add]
    exact Op.go (by omega) ih

theorem passing (l : 2≤n) (h : drop x n=join q west) (k j : Nat) (u : j<9) :
    Rule30.run (RingScan.row x) (2*k) (-↑n-↑k-↑j)=(word (rotate q k)).testBit j := by
  have p := (Stage.unpack (endless l h k)).1 j u
  rw [←run_eq,atTime,Cascade.frame] at p
  rwa [show -↑n-↑k-↑j=(0:Int)+↑(2*k:Nat)-↑(n+3*k+j:Nat) by omega]

end Rotor
end Latch
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
