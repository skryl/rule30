import Rule30.HiddenTileHollyNineReceive

/-! A fixed western program handles all nine possible inputs.
The antenna and the return tape depend on the distance alone. -/
namespace Rule30.HiddenTile.Holly.Home.Nine
open Fir (view)

open Rotor.Front.Pair.Compass (stock bit)
open Routing.Op (LeftEq)
open Ruler (frame)
open Restart (under)

def pair (n t : Nat) := Birch.pair (stock (66+t) (rail n-2)) (stock (66+t) (rail n-1))
def panel (y : Row) : Row := fun j => if j<0 then bottom y j else face.testBit j.toNat
def target (n : Nat) (y : Row) := view (panel y) (585-rail n-↑(date n))
def arm (n : Nat) (y : Row) : Row := fun j =>
  if j<rail n-2 then under (pair n) (rail n-2+↑(date n)) (date n) (target n y) j else low j
def Launched (x : Row) (n : Nat) (i : Phase) (y : Row) :=
  64≤n ∧ LeftEq x (arm n y) ∧ Strip x 0 400 (pulse i)
def port (x : Row) (n : Nat) := frame (sample x n 585) 449

variable {x y : Row} {i : Phase} {n : Nat}

theorem Launched.free (h : Launched x n i y) : Corridor x n i := by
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

theorem Corridor.pairs (h : Corridor x n i) (t : Nat) (l : t≤date n) :
    Strip (frame x t) (rail n-2) 2 (pair n t) := by
  intro k r
  rw [h.fence l (by omega) (by omega),pair]
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · rw [Int.natCast_zero,Int.add_zero]
    exact (show ∀a b : Bool,a=(Birch.pair a b).testBit 0 by decide) _ _
  rw [show rail n-2+↑(1:Nat)=rail n-1 by omega]
  exact (show ∀a b : Bool,b=(Birch.pair a b).testBit 1 by decide) _ _

theorem Launched.prepared (h : Launched x n i y) (j : Int) (l : j<583) :
    sample x n 585 j=panel y j := by
  have q := Restart.realized (x:=x) (t:=0) (d:=date n) (j:=rail n-2+↑(date n))
    (c:=pair n) (y:=target n y) (by
      intro r p
      rw [run,h.2.1 _ (by unfold rail at *;omega),arm,if_pos (by omega)]) (by
      intro t u
      rw [Nat.zero_add,show rail n-2+↑(date n)-↑(date n)-↑(0:Nat)=rail n-2 by omega]
      exact h.free.pairs t (by omega))
  rw [Nat.zero_add] at q
  rw [sample,view,frame,q _ (by omega),target,view]
  congr 1;omega

theorem Launched.set (h : Launched x n i y) : Set (sample x n 585) i := by
  refine ⟨h.free.contact 585,?_⟩
  intro k l
  by_cases g : k<583
  · rw [h.prepared _ (by omega),panel,if_neg (by omega)]
    simp
  rw [sample,view,h.free.fence (Nat.le_refl _) (by omega) (by omega),stock,
    bit.same (j:=93-585+↑k) (by unfold rail date;omega)]
  rcases (show k=583 ∨ k=584 by omega) with rfl|rfl <;> decide

theorem Launched.receive (h : Launched x n i y) :
    LeftEq (port x n) y ∧ Rule30.Packet.Has (port x n) 0 24 (message i) := by
  refine ⟨h.set.lower ?_,h.set.exposed⟩
  intro j l
  rw [h.prepared _ (by omega),panel,if_pos l]

theorem port.actual (x : Row) (n : Nat) :
    port x n=view (run x (960+10*n)) (↑n-217) := by
  funext j
  rw [port,sample,frameView,←Ruler.add,frame,view,date,rail]
  congr 1 <;> omega

end Rule30.HiddenTile.Holly.Home.Nine
