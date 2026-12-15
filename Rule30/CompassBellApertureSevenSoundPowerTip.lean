import Rule30.CompassBellApertureSevenSoundPowerWire

/-! The common clock can be aligned from the rightmost one.
Neither the bracket nor the initial rank is needed for this. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open Rotor.Front.Pair.Compass.Queue
open SparseTag (Bits)

def displacement (w : Bits) :=
  (master w.length).tap (site w.length (bracket w))-origin w.length
def tip (w : Bits) := radius-1-displacement w
def Last (x : Row) (r : Int) := x r=true ∧ ∀i>r,x i=false
def raised (x : Row) (r : Int) : Row := fun i => x (i-(radius-1-r))

theorem Last.after {x : Row} {r : Int} (h : Last x r) (t : Nat) :
    Last (Ruler.frame x t) r := by
  have g := Rotor.Front.Pair.Compass.Pulse.dark h.2 t
  exact ⟨g.1.trans h.1,g.2⟩

theorem Last.unique {x : Row} {r q : Int} (h : Last x r) (g : Last x q) : r=q := by
  rcases Int.lt_trichotomy r q with l|l|l
  · exact False.elim (Bool.false_ne_true ((h.2 _ l).symm.trans g.1))
  · exact l
  exact False.elim (Bool.false_ne_true ((g.2 _ l).symm.trans h.1))

private theorem topOf (v : Bits) : Last (Flare.Focus.rawOrigin v).x (↑v.length+1) := by
  have a : Last (Flare.Focus.train v).seed (↑v.length+1) := by
    change Last (HeadSplit.header v.length _) _
    exact ⟨by rw [HeadSplit.header,if_pos (.inr rfl)],HeadSplit.above _ _⟩
  exact a.after 1

private theorem resetX (c : Fast.Clock) (m u : Nat) :
    (Bank.master (ForwardLoom.Spark.reset c u) m 0).x=Ruler.frame c.x (c.P*u) := rfl

theorem sentinel (n : Nat) : Last (master n).x (radius-1) := by
  have r := (topOf (Fast.raw program)).after
    ((Flare.Focus.Path.seed program).P*ForwardLoom.Spark.shift
      (Flare.Focus.Path.seed program) ForwardLoom.Spark.empty (horizon n+1))
  rw [show radius-1=↑(Fast.raw program).length+1 by unfold radius;omega]
  rw [master,ref,ForwardLoom.Spark.ref,resetX]
  exact r

theorem above (w : Bits) (t : Nat) (i : Int) (l : origin w.length≤i) :
    Ruler.frame (code.row w) t i=
    Ruler.frame ((master w.length).row (entry w)) t (i+displacement w) := by
  have z := fixed w
  rw [tap] at z
  let q := feed w
  have e : q.shift-533*↑(offset w)=displacement w := by
    rw [displacement,master,Bank.tap,←z,Shell.Feed.shift]
    change (ref w.length).tap (site w.length (bracket w))-(feed w).ray-_=_
    omega
  have g := q.trace t (i-533*↑(offset w)) (by unfold q;omega)
  rw [encoded,physical,Balance.translated,view,g,←e,
    show i-533*↑(offset w)+q.shift=i+(q.shift-533*↑(offset w)) by omega,master,Bank.row]
  rfl

theorem nearTip (w : Bits) : origin w.length<tip w := by
  have h : (master w.length).tap (site w.length (bracket w))≤0 := by
    rw [master,Bank.tap]
    change (0:Int)-↑((ref w.length).distance _)≤0
    omega
  unfold tip displacement radius;omega

theorem rightmost (w : Bits) (t : Nat) : Last (Ruler.frame (code.row w) t) (tip w) := by
  have g := ((sentinel w.length).after ((master w.length).P*entry w)).after t
  have h := nearTip w
  constructor
  · rw [above _ _ _ (by omega),show tip w+displacement w=radius-1 by unfold tip;omega]
    exact g.1
  intro i l
  rw [above _ _ _ (by omega)]
  exact g.2 _ (by unfold tip at l;omega)

end Rule30.Watched.Control.Seven.Edge.Sound.Population
