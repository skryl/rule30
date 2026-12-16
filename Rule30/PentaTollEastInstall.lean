import Rule30.PentaTollEastReceive

namespace Rule30.Penta.Toll.East
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8500

/-! Place the new face in the existing length-5752 lane.
The moving reference and the contact times are unchanged. -/

open HiddenTile.Holly.Home (rail date pair low pulse Corridor)
open Rotor.Front.Pair.Compass (bit)
open Fir (view)

def panel (y : Row) : Row := fun j => if j<0 then bottom y j else face.testBit j.toNat
def target (n : Nat) (y : Row) := view (panel y) (426-rail n-↑(date n))
def arm (n : Nat) (y : Row) : Row := fun j =>
  if j<rail n-2 then Restart.under (pair n) (rail n-2+↑(date n)) (date n) (target n y) j else low j

def Loaded (x : Row) (n : Nat) (a : State) (y : Row) :=
  40≤n ∧ LeftEq x (arm n y) ∧ Strip x 0 308 (pulse (Holly.Home.label (seat a)))

variable {x y : Row} {n : Nat} {a : State}

theorem clear (h : Loaded x n a y) :
    Corridor x n (Holly.Home.label (seat a)) := by
  refine ⟨h.1,fun j => if j<rail n-2 then low j else x j,⟨?_,?_⟩,?_⟩
  · intro j l
    dsimp only
    rw [h.2.1 _ l,arm]
    split <;> rfl
  · intro k l
    dsimp only
    rw [if_neg (by unfold rail;omega)]
    exact h.2.2 k l
  intro j u
  exact (if_neg (by omega)).symm

theorem prepared (h : Loaded x n a y) (j : Int) (l : j<424) :
    sample x n j=panel y j := by
  have q := Restart.realized (x:=x) (t:=0) (d:=date n) (j:=rail n-2+↑(date n))
    (c:=pair n) (y:=target n y) (by
      intro r p
      rw [run,h.2.1 _ (by unfold rail at *;omega),arm,if_pos (by omega)]) (by
      intro t u
      rw [Nat.zero_add,show rail n-2+↑(date n)-↑(date n)-↑(0:Nat)=rail n-2 by omega]
      exact (clear h).pairs t (by omega))
  rw [Nat.zero_add] at q
  rw [sample,view,Ruler.frame,q _ (by omega),target,view]
  congr 1;omega

theorem set (h : Loaded x n a y) : Set (sample x n) (choose a (mouth (sample x n))) := by
  refine ⟨by rw [identity];exact (clear h).contact,?_,?_⟩
  · intro k l
    by_cases g : k<424
    · rw [prepared h _ (by omega),panel,if_neg (by omega)]
      simp
    rw [sample,view,(clear h).fence (Nat.le_refl _) (by omega) (by omega),
      Rotor.Front.Pair.Compass.stock,bit.same (j:=93-426+↑k) (by unfold rail date;omega)]
    rcases (show k=424 ∨ k=425 by omega) with rfl|rfl <;> decide
  exact (show ∀i : State,∀b : Bool,label (choose i b)=0 → (choose i b).val=b.toNat
    by decide +kernel) _ _

theorem receive (h : Loaded x n a y) :
    LeftEq (port x n) y ∧ Has (port x n) 0 24 (message (choose a (mouth (sample x n)))) := by
  refine ⟨(set h).lower ?_,(set h).exposed⟩
  intro j l
  rw [prepared h _ (by omega),panel,if_pos l]

end Rule30.Penta.Toll.East
