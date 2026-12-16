import Rule30.PentaTollEyeRead
import Rule30.HiddenTileHollyInstall

/-! The same 5,752-step Holly lane feeds the shorter face.
The eastern input is read at a common time and position
for both possible incoming phases. -/
namespace Rule30.Penta.Toll.Eye
open Rule30.HiddenTile
open Fir (view)
open Holly.Home (rail date pair pulse low Corridor frameView)
open Rotor.Front.Pair.Compass (stock bit)
open Routing.Op (LeftEq)
open Restart (under)
set_option Elab.async false

def panel (y : Row) : Row := fun j => if j<0 then bottom y j else face.testBit j.toNat
def target (y : Row) := view (panel y) (312-rail 5752-↑(date 5752))
def arm (y : Row) : Row := fun j =>
  if j<rail 5752-2 then under (pair 5752) (rail 5752-2+↑(date 5752))
    (date 5752) (target y) j else low j

def sample (x : Row) := view (Ruler.frame x (date 5752)) (rail 5752-312)
def port (x : Row) := Ruler.frame (sample x) 236
def Sent (x : Row) (q : Bool) (y : Row) :=
  LeftEq x (arm y) ∧ Strip x 0 308 (pulse (delay q))

variable {x y : Row} {q : Bool}

theorem Sent.free (h : Sent x q y) : Corridor x 5752 (delay q) := by
  refine ⟨by decide,fun j => if j<rail 5752-2 then low j else x j,⟨?_,?_⟩,?_⟩
  · intro j l
    dsimp only
    rw [h.1 _ l,arm]
    split <;> rfl
  · intro k l
    dsimp only
    rw [if_neg (by unfold rail;omega)]
    exact h.2 k l
  intro j u
  exact (if_neg (by omega)).symm

theorem Sent.prepared (h : Sent x q y) (j : Int) (l : j<310) : sample x j=panel y j := by
  have g := Restart.realized (x:=x) (t:=0) (d:=date 5752) (j:=rail 5752-2+↑(date 5752))
    (c:=pair 5752) (y:=target y) (by
      intro r p
      rw [run,h.1 _ (by unfold rail at *;omega),arm,if_pos (by omega)]) (by
      intro t u
      rw [Nat.zero_add,show rail 5752-2+↑(date 5752)-↑(date 5752)-↑(0:Nat)=rail 5752-2 by omega]
      exact h.free.pairs t (by omega))
  rw [Nat.zero_add] at g
  rw [sample,view,Ruler.frame,g _ (by omega),target,view]
  congr 1;omega

theorem transfer (x : Row) (t : Nat) (j : Int) :
    Ruler.frame (sample x) t j=Ruler.frame (Holly.Home.sample x 5752) t (114+j) := by
  rw [sample,Holly.Home.sample,frameView,frameView]
  congr 1;omega

theorem Sent.set (h : Sent x q y) : Set (sample x) q := by
  have g := h.free.contact
  constructor
  · intro t a j l u
    rw [transfer,g.1 t a _ (by omega) (by omega)]
    congr 1;omega
  · intro j l
    rw [transfer,show (114:Int)+(312+↑j)=426+↑j by omega]
    exact g.2 j l
  intro k l
  by_cases a : k<310
  · rw [h.prepared _ (by omega),panel,if_neg (by omega)]
    simp
  rw [sample,view,h.free.fence (Nat.le_refl _) (by omega) (by omega),stock,
    bit.same (j:=93-312+↑k) (by unfold rail date;omega)]
  rcases (show k=310 ∨ k=311 by omega) with rfl|rfl <;> decide

theorem Sent.receive (h : Sent x q y) :
    LeftEq (port x) y ∧ Rule30.Packet.Has (port x) 0 24 (message q (pick (sample x))) := by
  refine ⟨h.set.lower ?_,h.set.exposed⟩
  intro j l
  rw [h.prepared _ (by omega),panel,if_pos l]

theorem port_actual (x : Row) : port x=view (run x 58107) 5620 := by
  funext j
  rw [port,sample,frameView,←Ruler.add,Ruler.frame,view,date,rail]
  congr 1 <;> omega

theorem pick_actual (x : Row) : pick (sample x)=run x 57958 5750 := by
  rw [pick,sample,frameView,←Ruler.add,Ruler.frame,date,rail]
  congr 1 <;> omega

end Rule30.Penta.Toll.Eye
