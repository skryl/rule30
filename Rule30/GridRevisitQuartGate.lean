import Rule30.GridRevisitQuartFace

/-! Add a literal population to the two retained bits. Remove an
available floor, then convert the remaining delay to five distinguishable
register values, with a common output for every delay at least four. -/
namespace Rule30.Grid.Revisit.Quart
open HiddenTile
open Ruler (frame)
open Fir (view)
open Routing.Op (LeftEq)
open Buffer (idlePair)
open Threshold (Delay)

def receive (y : Row) : Row := fun i =>
  if i< -278 then Restart.under Face.tone (-61) 217 (view y 61) i
  else Face.wall.testBit (i+278).toNat

variable {x y : Row} {u : Nat} {w : List Bool} {k : Nat}

theorem received (h : Delay x 0 u) (l : LeftEq x (receive y)) :
    Holly.Packet (view (run x 217) (-61)) y (Face.code (Face.clamp u)) := by
  have g : Face.Loaded (view x (-278)) u := by
    constructor
    · intro i hi
      rw [view,l _ (by omega),receive,if_neg (by omega),
        show (-278+(0+↑i)+278:Int).toNat=i by omega]
    constructor
    · intro t ht i hi
      rw [Holly.Home.frameView,show (-278:Int)+(278+↑i)=0+↑i by omega]
      exact h.1 _ ht i hi
    obtain ⟨i,m,z⟩ := h.2
    refine ⟨i,m,?_⟩
    intro r hr
    rw [Holly.Home.frameView,show (-278:Int)+(278+↑r)=0+↑r by omega]
    exact z _ hr
  have f := g.final
  have p := Restart.realized (x:=x) (t:=0) (j:= -61) (d:=217)
    (c:=Face.tone) (y:=view y 61) (by
      intro i hi
      rw [run,l _ (by omega),receive,if_pos (by omega)]) (by
      intro t ht i hi
      have a := f.2 t ht i hi
      rw [Holly.Home.frameView,Int.zero_add] at a
      rw [Nat.zero_add,show (-61:Int)-↑(217:Nat)-↑(0:Nat)= -278 by omega]
      exact a)
  rw [Nat.zero_add] at p
  constructor
  · intro i hi
    rw [view,p _ (by omega),view,show (61:Int)+(-61+i)=i by omega]
  intro i hi
  have a := f.1 i hi
  rw [Holly.Home.frameView,frame,
    show (-278:Int)+(0+↑i)+↑(217:Nat)= -61+(0+↑i) by omega] at a
  exact a

def cut (w : List Bool) (k : Nat) := 714*w.length+17*k
def atRay (w : List Bool) : Int := -↑(Pace.width (Pace.path w))
def port (w : List Bool) (k : Nat) := atRay w+↑(cut w k)
def rest (w : List Bool) (k u : Nat) := w.count true+u-k

def beam (w : List Bool) (k : Nat) (y : Row) : Row := fun i =>
  if i<atRay w then Restart.under idlePair (port w k) (cut w k) (view y (-(port w k))) i
  else (Balance.image 0 (Pace.path w)).testBit (i-atRay w).toNat

theorem exposed (l : LeftEq x (beam w k y)) : Pace.Cold x 0 0 (Pace.path w) := by
  apply Balance.cold
  intro i hi
  rw [l _ (by omega),beam,if_neg (by unfold atRay;omega),atRay,
    show (0-↑(Pace.width (Pace.path w))+↑i-(-↑(Pace.width (Pace.path w))):Int).toNat=i by omega]

theorem measured (h : Delay x 0 u) (l : LeftEq x (beam w k y))
    (g : k≤w.count true+u) :
    let z := view (run x (cut w k)) (port w k)
    Delay z 0 (rest w k u) ∧ LeftEq z y := by
  have f := exposed l
  have d := ((h.add f).shift g)
  rw [←Ruler.add,Int.zero_sub] at d
  have p := Restart.realized (x:=x) (d:=cut w k) (t:=0) (j:=port w k)
    (c:=idlePair) (y:=view y (-(port w k))) (by
      intro i hi
      unfold port at hi
      rw [run,l _ (by unfold atRay at hi;omega),beam,if_pos (by omega)]) (by
      intro t ht
      rw [Nat.zero_add,port,Int.natCast_zero,Int.sub_zero,Int.add_sub_cancel,atRay,←Int.zero_sub]
      exact h.before f (by unfold cut at ht;omega))
  rw [Nat.zero_add] at p
  constructor
  · have v := slide d
    rw [view_frame] at v
    exact v
  intro i hi
  rw [view,p _ (by omega),view,show -(port w k)+(port w k+i)=i by omega]

end Rule30.Grid.Revisit.Quart
