import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightEntryBack

/-!
A literal initial row for arbitrary positive separation, arbitrary next controller and unrestricted trailing storage.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def start (n : Nat) : Int := -9*↑n

def row (n : Nat) (u v z : Bool) (p e : Nat → Bool) : Row :=
  fun i =>
    let a := start n
    if i<a then backing u z p (8*n) (a-1-i).toNat
    else if i<7*↑n+6 then lane n u v z false (i-a).toNat
    else e (i-7*↑n-6).toNat

theorem loaded (n : Nat) (u v z : Bool) (p e : Nat → Bool) :
    Edge (row n u v z p e) (start n) (backing u z p (8*n)) ∧
    Gap (row n u v z p e) (start n) n u v z false := by
  constructor
  · intro j
    rw [row,if_pos (by omega),show (start n-1-(start n-1-↑j)).toNat=j by omega]
  intro i a
  rw [row,if_neg (by omega),if_pos (by unfold start;omega),
    show (start n+↑i-start n).toNat=i by omega]

theorem beyond (n : Nat) (u v z : Bool) (p e : Nat → Bool) (i : Nat) :
    row n u v z p e (7*↑n+6+↑i)=e i := by
  rw [row,if_neg (by unfold start;omega),if_neg (by omega),
    show ((7:Int)*↑n+6+↑i-7*↑n-6).toNat=i by omega]

theorem entry (n : Nat) (b : 0<n) (u v z : Bool) (p e : Nat → Bool) :
    Edge (Rule30.run (row n u v z p e) (8*n)) (-↑n) p ∧
    word (Rule30.run (row n u v z p e) (8*n)) (-↑n) 6=arithmetic u v z := by
  have a := loaded n u v z p e
  have d := running a.1 a.2 (8*n) (by omega)
  rw [Nat.sub_self,backing] at d
  rw [show -(↑n:Int)=start n+↑(8*n:Nat) by unfold start;omega]
  exact ⟨d,encounter a.2 b⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
