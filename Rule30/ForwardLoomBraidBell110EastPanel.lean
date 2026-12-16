import Rule30.ForwardLoomBraidBell110EastGate

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

open Rotor.Front.Pair.Compass (stock)
open Holly.Home (label low pulse rail Trigger)

def edge (t : Nat) := Birch.pair (stock (99+t) (-8228)) (stock (99+t) (-8227))
def arm (y : Row) : Row := fun j =>
  if j< -8228 then Restart.under edge 822 9050 (view (tail y) (-824)) j else low j
def kind (b : Bool) := label (enter (lap (pick b)))
def Launched (x : Row) (b : Bool) (y : Row) :=
  LeftEq x (arm y) ∧ Strip x 0 308 (pulse (kind b))
def extension (x : Row) : Row := fun j => if j< -8228 then low j else x j
def sample (x : Row) := view (run x 9050) 824

variable {x y : Row} {b : Bool} {t : Nat}

theorem Launched.full (g : Launched x b y) : Trigger (extension x) (kind b) := by
  constructor
  · intro j l
    rw [extension,g.1 _ l,arm]
    split <;> rfl
  intro k l
  rw [extension,if_neg (by omega)]
  exact g.2 k l

theorem extended (x : Row) (t : Nat) (j : Int) (l : -8228≤j) :
    Ruler.frame x t j=Ruler.frame (extension x) t j := by
  apply Ruler.same (a:= -8228) _ t _ l
  intro k h
  exact (if_neg (by omega)).symm

theorem Launched.travel (g : Launched x true y) : Holly.Home.Corridor (extension x) 869 1 :=
  ⟨by decide,extension x,g.full,fun _ _ => rfl⟩

theorem Launched.pairs (g : Launched x true y) (l : t<9050) :
    Strip (Ruler.frame x t) (-8228) 2 (edge t) := by
  intro k r
  have h := g.travel.early (t:=t) (j:= -8228+↑k)
    (by change t<9050;exact l) (by unfold rail;omega) (by unfold rail;omega)
  rw [extended _ _ _ (by omega),h,edge]
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact (show ∀a b : Bool,a=(Birch.pair a b).testBit 0 by decide) _ _
  exact (show ∀a b : Bool,b=(Birch.pair a b).testBit 1 by decide) _ _

theorem finalStock : ∀k : Fin 4,
    (if (-8228:Int)+k.val= -8226 then false else stock (99+9050) (-8228+k.val))=
      (8:Nat).testBit k.val := by decide +kernel

theorem Launched.arrived (g : Launched x true y) :
    Has (sample x) (-2) 4 8 := by
  intro k r
  have h := g.travel.final (j:= -8228+↑k)
    (by unfold rail;omega) (by unfold rail;omega)
  change Ruler.frame (extension x) 9050 (-8228+↑k)=
    (if (-8228:Int)+k= -8226 then false else stock (99+9050) (-8228+k)) at h
  rw [←extended _ _ _ (by omega),Ruler.frame,
    show (-8228:Int)+↑k+↑(9050:Nat)=824+(-2+↑k) by omega] at h
  exact (finalStock ⟨k,r⟩).symm.trans h.symm

theorem Launched.prepared (g : Launched x true y) :
    LeftEq (sample x) (tail y) ∧ header (sample x) := by
  have q := Restart.realized (x:=x) (t:=0) (d:=9050) (j:=822)
    (c:=edge) (y:=view (tail y) (-824)) (by
      intro r p
      rw [run,g.1 _ (by omega),arm,if_pos (by omega)]) (by
      intro t u
      rw [Nat.zero_add]
      exact g.pairs u)
  rw [Nat.zero_add] at q
  constructor
  · intro i l
    by_cases b : i< -2
    · rw [sample,view,q _ (by omega),view,show (-824:Int)+(824+i)=i by omega]
    have code := (Routing.Op.ready safe (Bell110.send.load y)).1
    rcases (show i= -2 ∨ i= -1 by omega) with rfl|rfl
    · exact (g.arrived 0 (by decide)).symm.trans (code 11 (by decide))
    exact (g.arrived 1 (by decide)).symm.trans (code 12 (by decide))
  intro k l
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact g.arrived 2 (by decide)
  exact g.arrived 3 (by decide)

end Rule30.ForwardLoom.Braid.Bell110Dock.East
