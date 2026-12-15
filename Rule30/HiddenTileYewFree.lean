import Rule30.HiddenTileYewSettle

/-! A shift cannot return the entire dormant plate. The lower edge
of the changed interval is bounded by the size of the reservation. -/
namespace Rule30.HiddenTile.Yew
open Ruler (frame)
open Rotor.Front.Pair.Compass (stock bit)

variable {x y : Row} {i : Int} {d t : Nat}

def Leading (x : Row) (i : Int) := x i=true ∧ ∀j<i,x j=false

theorem Leading.advance (g : Leading x i) (u : Nat) :
    Leading (frame x u) (i-2*↑u) := by
  induction u with
  | zero => simpa only [Ruler.origin,Int.natCast_zero,Int.mul_zero,Int.sub_zero] using g
  | succ u ih =>
    rw [Ruler.add]
    constructor
    · rw [Rotor.tick,ih.2 _ (by omega),ih.2 _ (by omega),
        show i-2*↑(u+1:Nat)+2=i-2*↑u by omega,ih.1]
      rfl
    intro j l
    rw [Rotor.tick,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem closed.live (y : Row) (t : Nat) : ∃i,frame (closed y) t i=true := by
  have a : ∀i≥ -1, closed y i=stock 65 i := by
    intro i l
    rw [closed,if_neg (by omega),stock]
    exact bit.same (by omega)
  let i := (-(95+11*(65+↑t:Int)))%101
  refine ⟨i,?_⟩
  have h := (Ruler.same a t i (by unfold i;omega)).trans
    (congrFun (Rotor.Front.Pair.Compass.DoubleTape.phase _ _) i)
  rw [h,stock,bit.same (j:=0) (by unfold i;omega)]
  decide

theorem Clear.leading (g : Clear (closed y) t) :
    ∃i, Leading (frame (closed y) t) i ∧ -2*↑t-2<i := by
  let z := fun i : Int => frame (closed y) t (-i)
  have p : z≠blank := by
    intro h
    obtain ⟨i,a⟩ := closed.live y t
    have b := congrFun h (-i)
    rw [show z (-i)=frame (closed y) t i by unfold z;rw [Int.neg_neg],a] at b
    contradiction
  obtain ⟨j,e⟩ := exists_rightmost p (r:=2*↑t+2) (fun k h => g (-k) (by omega))
  have v : frame (closed y) t (-j)=true :=
    (by decide : ∀x : Bool,x≠false → x=true) _ e.1
  refine ⟨-j,⟨v,?_⟩,?_⟩
  · intro i h
    have f := e.2 (-i) (by omega)
    rw [show z (-i)=frame (closed y) t i by unfold z;rw [Int.neg_neg]] at f
    exact f
  exact Classical.byContradiction (fun f => by rw [g _ (by omega)] at v;contradiction)

theorem Clear.moved (g : Clear (closed y) t) (h : 0<d) :
    ∃i : Int,(-2:Int)*↑t-2-2*↑d≤i ∧ frame (closed y) d i≠closed y i := by
  obtain ⟨i,l,p⟩ := g.leading
  have e := (l.advance d).1
  rw [←Ruler.add,Nat.add_comm,Ruler.add] at e
  apply Classical.byContradiction
  intro f
  have a : ∀j≥i-2*↑d,frame (closed y) d j=closed y j := by
    intro j hi
    exact Classical.byContradiction (fun z => f ⟨j,by omega,z⟩)
  rw [Ruler.same a t _ (by omega),l.2 _ (by omega)] at e
  contradiction

end Rule30.HiddenTile.Yew
