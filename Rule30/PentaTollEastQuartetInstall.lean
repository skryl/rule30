import Rule30.PentaTollEastQuartetReceive
import Rule30.PentaTollEastQuartetFence

namespace Rule30.Penta.Toll.East.Quartet
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8500

/-! The extra guard from the final eastbound leg makes all
but the last site of the face available for the common preload. -/

open HiddenTile.Holly.Home (rail low pulse Trigger Corridor)
open Rotor.Front.Pair.Compass (bit)
open Fir (view)

def pair (n t : Nat) := Birch.pair (Rotor.Front.Pair.Compass.stock (99+t) (rail n-1))
  (Rotor.Front.Pair.Compass.stock (99+t) (rail n))
def panel (y : Row) : Row := fun j => if j<0 then bottom y j else face.testBit j.toNat
def target (n : Nat) (y : Row) := view (panel y) (426-rail n-↑(Holly.Home.date n))
def arm (n : Nat) (y : Row) : Row := fun j =>
  if j<rail n-1 then Restart.under (pair n) (rail n-1+↑(Holly.Home.date n)) (Holly.Home.date n) (target n y) j else low j

def Loaded (x : Row) (n : Nat) (y : Row) :=
  40≤n ∧ LeftEq x (arm n y) ∧ Strip x 0 308 (pulse 0)
def shadow (x : Row) (n : Nat) : Row := fun j => if j<rail n-1 then low j else x j

variable {x y : Row} {n : Nat}

theorem clear (h : Loaded x n y) : Trigger (shadow x n) 0 := by
  constructor
  · intro j l
    rw [shadow,h.2.1 _ l,arm]
    split <;> rfl
  intro k l
  rw [shadow,if_neg (by unfold rail;omega)]
  exact h.2.2 k l

theorem copy (x : Row) (n t : Nat) {j : Int} (l : rail n-1≤j) :
    Ruler.frame x t j=Ruler.frame (shadow x n) t j := by
  apply Ruler.same (a:=rail n-1) _ _ _ l
  intro k p
  rw [shadow,if_neg (by omega)]

theorem corridor (h : Loaded x n y) : Corridor (shadow x n) n 0 :=
  ⟨h.1,shadow x n,clear h,fun _ _ => rfl⟩

theorem pairs (h : Loaded x n y) (t : Nat) (l : t<Holly.Home.date n) :
    Strip (Ruler.frame x t) (rail n-1) 2 (pair n t) := by
  intro k r
  rw [copy x n t (by omega),pair]
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · rw [Int.natCast_zero,Int.add_zero,(corridor h).fence (by omega) (by omega) (by omega)]
    exact (show ∀a b : Bool,a=(Birch.pair a b).testBit 0 by decide) _ _
  rw [show rail n-1+↑(1:Nat)=rail n by omega,safe (clear h) h.1 l]
  exact (show ∀a b : Bool,b=(Birch.pair a b).testBit 1 by decide) _ _

theorem prepared (h : Loaded x n y) (j : Int) (l : j<425) :
    sample x n j=panel y j := by
  have q := Restart.realized (x:=x) (t:=0) (d:=Holly.Home.date n) (j:=rail n-1+↑(Holly.Home.date n))
    (c:=pair n) (y:=target n y) (by
      intro r p
      rw [run,h.2.1 _ (by unfold rail at *;omega),arm,if_pos (by omega)]) (by
      intro t u
      rw [Nat.zero_add,show rail n-1+↑(Holly.Home.date n)-↑(Holly.Home.date n)-↑(0:Nat)=rail n-1 by omega]
      exact pairs h _ u)
  rw [Nat.zero_add] at q
  rw [sample,view,Ruler.frame,q _ (by omega),target,view]
  congr 1;omega

theorem set (h : Loaded x n y) : Set (sample x n) := by
  have f : Has (sample x n) 0 426 face := by
    intro k l
    by_cases g : k<425
    · rw [prepared h _ (by omega),panel,if_neg (by omega)]
      simp
    rw [sample,view,copy x n _ (by omega),(corridor h).fence (Nat.le_refl _) (by omega)
      (by omega),Rotor.Front.Pair.Compass.stock,bit.same (j:=93-426+↑k) (by unfold rail Holly.Home.date;omega),
      show k=425 by omega]
    decide
  apply f.append (m:=2) (b:=2)
  intro k l
  have g := (corridor h).contact.2 k l
  rw [show wait 0=0 by rfl,Ruler.origin,sample,view] at g
  rw [sample,view,copy x n _ (by omega)]
  exact g.symm

theorem receive (h : Loaded x n y) :
    LeftEq (port x n) y ∧ Has (port x n) 0 24 (message (input (sample x n))) := by
  refine ⟨(set h).lower ?_,(set h).exposed⟩
  intro j l
  rw [prepared h _ (by omega),panel,if_pos l]

end Rule30.Penta.Toll.East.Quartet
