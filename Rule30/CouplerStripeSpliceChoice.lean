import Rule30.CouplerStripeSpliceCount

/-! An occupied receiver and one remote toggle. Both settings
start from exactly the same row outside that single cell. -/
namespace Rule30.WriteChain.Splice
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def command (k : Nat) (c : Bool) : Code := fun i =>
  if i=0 then (true,false) else if i=k+1 then (c,true) else (false,false)

def probe (k m w : Nat) (c : Bool) := box (command k c) 0 k m w
def remote (k m : Nat) := source k m+12*↑(k+1:Nat)

theorem select (k : Nat) (c : Bool) (a : 0<k) :
    First (Relay.tail (command k c) 0) k := by
  refine ⟨a,?_,?_⟩
  · intro j l
    rw [Relay.tail,command,if_neg (by omega),if_neg (by omega)]
  rw [Relay.tail,command,if_neg (by omega),if_pos (by omega)]
  simp [Active]

theorem address (p : Code) (i k m w : Nat) (j : Nat) (l : j≤k+w+1) :
    let x := box p i k m w
    let z := source k m+12*↑j
    x z=(p (i+j)).1 ∧ x (z+1)=(p (i+j)).2 := by
  dsimp only
  rw [box,Int.add_assoc,literal _ _ _ _ _ _ (by omega) (by unfold span writeTime date;omega),
    literal _ _ _ _ _ _ (by omega) (by unfold span writeTime date;omega)]
  rw [Relay.row,offset,offset,show 5+12*↑j+Relay.start i=Relay.site (i+j) by
    unfold Relay.start Relay.site;omega,
    show 5+(12*↑j+1)+Relay.start i=Relay.site (i+j)+1 by unfold Relay.start Relay.site;omega]
  exact (Relay.literal p (i+j)).2.2

theorem pins (k m w : Nat) (c : Bool) :
    let x := probe k m w c
    x (source k m)=true ∧ x (source k m+1)=false ∧
      x (remote k m)=c ∧ x (remote k m+1)=true := by
  have a := address (command k c) 0 k m w 0 (by omega)
  have b := address (command k c) 0 k m w (k+1) (by omega)
  dsimp only at a b
  rw [show source k m+12*↑(0:Nat)=source k m by omega] at a
  have d : command k c (0+(k+1))=(c,true) := by rw [command,if_neg (by omega),if_pos (by omega)]
  rw [d] at b
  exact ⟨a.1,a.2,b⟩

private theorem unchanged (k : Nat) (a b : Bool) (u : Int)
    (h : u≠12*↑(k+1:Nat)) :
    Relay.row (command k a) 0 (5+u)=Relay.row (command k b) 0 (5+u) := by
  simp only [Relay.row,offset,wire,Relay.start,
    show 5+u+12*(↑(0:Nat)+1)-17=u by omega]
  by_cases l : u<0
  · rw [if_pos l,if_pos l]
  rw [if_neg l,if_neg l]
  by_cases p : u%12=0
  · have n : (u/12).toNat≠k+1 := by omega
    rw [if_pos p,if_pos p,command,command,if_neg n,if_neg n]
  rw [if_neg p,if_neg p]
  by_cases q : u%12=1
  · rw [if_pos q,if_pos q,command,command]
    split
    · rfl
    split <;> rfl
  rw [if_neg q,if_neg q]

theorem single (k m w : Nat) (a b : Bool) (i : Int) (h : i≠remote k m) :
    probe k m w a i=probe k m w b i := by
  unfold probe box field
  dsimp only
  have e := unchanged k a b (i-source k m) (by unfold remote at h;omega)
  rw [e]
  rfl

end Rule30.WriteChain.Splice
