import Rule30.CompassGrowthCounterArmsDeadline

/-!
The branch-selecting bit is written by Rule 30 itself. The output of
each word's final test becomes the physical input of the next word.
The suffix can be entered with either program label.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms

def focus (k : Nat) (m : Money) := 8*count k m
def suffix {k : Nat} (p : Program k) (m : Money) (t : Nat) :=
  commands (stream p m) t (count k m-t)

def wire (k : Nat) (m : Money) (z : Row) (t i : Nat) :=
  run z (i-t) (site (count k m) i)

structure Loaded {k : Nat} (p : Program k) (m : Money) (t : Nat) (v : Bool) (z : Row) : Prop
    extends Start p m t where
  ready : Ready z (focus k m) (suffix p m t)
  state : z (site (count k m) t)=v

namespace Loaded
variable {k : Nat} {p : Program k} {m : Money} {t : Nat} {v : Bool} {z : Row}
  (w : Loaded p m t v z)
include w

theorem observed {i : Nat} (l : t≤i) (a : i≤count k m) :
    Ready (run z (i-t)) (focus k m) (suffix p m i) ∧
    wire k m z t i=label (path p m t v i) := by
  have b : Ready (run z (t-t)) (focus k m) (suffix p m t) ∧
      wire k m z t t=label (path p m t v t) := by
    rw [wire,path,Nat.sub_self,iterateSource]
    exact ⟨w.ready,w.state⟩
  induction i with
  | zero => rw [show 0=t by omega];exact b
  | succ i ih =>
    by_cases e : i+1=t
    · rw [e];exact b
    obtain ⟨d,r⟩ := ih (by omega) (by omega)
    rw [suffix,show count k m-i=count k m-(i+1)+1 by omega,commands] at d
    have f := d.written
    have q : site (count k m) (i+1)=site (count k m) i-1 := by unfold site;omega
    rw [value,value,shift,focus,position _ _ a,←run_add,q,Int.sub_add_cancel] at f
    rw [wire,show i+1-t=i-t+1 by omega,q,w.toStart.connection v (by omega),←r,f,run_add]
    exact ⟨d.next,driven _ _⟩

theorem live {i : Nat} (l : t≤i) (a : i≤count k m) (g : (path p m t v i).pc≠none) :
    let s := path p m t v i
    let b := wire k m z t i
    s=candidate p m i b ∧ machine p s.pc=instruction p (slot k i) b := by
  dsimp only
  have e := ((w.toStart.agrees v l).live g).1
  rw [e,(w.observed l a).2]
  exact ⟨rfl,rfl⟩

theorem written {i : Nat} (l : t≤i) (a : i<count k m) :
    let y := run z (i-t)
    let j := site (count k m) i
    let g := stream p m i
    y (j-2)=g.low ∧ y (j-1)=g.high ∧ step y (j-1)=wire k m z t (i+1) ∧
      wire k m z t (i+1)=transition p m i (wire k m z t i) := by
  obtain ⟨d,r⟩ := w.observed l (Nat.le_of_lt a)
  rw [suffix,show count k m-i=count k m-(i+1)+1 by omega,commands] at d
  obtain ⟨x,y⟩ := d.pins
  have q : site (count k m) (i+1)=site (count k m) i-1 := by unfold site;omega
  rw [focus,position _ _ a,q] at x y
  rw [show site (count k m) i-1-1=site (count k m) i-2 by omega] at x
  refine ⟨x,y,?_,?_⟩
  · rw [wire,show i+1-t=i-t+1 by omega,q,run_add];rfl
  rw [(w.observed (Nat.le_succ_of_le l) a).2,w.toStart.connection v l,r]

end Loaded
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms
