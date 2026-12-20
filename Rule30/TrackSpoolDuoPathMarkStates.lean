import Rule30.TrackSpoolDuoPathMarkRipple
import Rule30.TrackSpoolDuoPathBitmap

/-! The two sparse streams are the actual selected-axis bitmaps
of the source's first and second left banks. The registers can
be unbounded. The number of executed instructions remains two. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Mark
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
set_option Elab.async false
set_option maxHeartbeats 220000

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))
    (u : Twin.Bank)

def lower := Twin.halve (axis p s.pc) false u
def upper := Twin.finish (axis p s.pc) (tested p s)
  (Twin.halve (axis p s.pc) (tested p s) u)

variable {p s u} {v : Twin.Bank} {x : Row} {z : Int}

theorem pass (p : Program (Fin n)) (a : Twin.Fit s u) (b : Twin.Fit s v)
    (e : Twin.mode (p s.pc)=.prefix) :
    let t := Two.step p s
    let u' := lower p s u
    let v' := upper p s v
    Twin.advance p (Twin.load s.pc u v)=Twin.load t.pc u' v' ∧
    Twin.Fit t u' ∧ Twin.Fit t v' := by
  obtain ⟨x,_,y,z⟩ := Joint.bitmap p s a b e
  exact ⟨x,y,z⟩

theorem states (d : Ready p s.pc x z (symbols s.pc u v)) (a : Twin.Fit s u)
    (b : Twin.Fit s v) (e : Twin.mode (p s.pc)=.prefix)
    (f : Twin.mode (p (Two.step p s).pc)=.prefix) :
    let t := Two.step p s
    let y := Two.step p t
    let u' := lower p s u
    let v' := upper p s v
    let u'' := lower p t u'
    let v'' := upper p t v'
    let w := Twin.load s.pc u v
    let w' := Twin.advance p w
    let w'' := Twin.advance p w'
    let m := (symbols s.pc u v).length
    let g := tested p s
    let single := Pair.same p s.pc g
    w'=Twin.load t.pc u' v' ∧ w''=Twin.load y.pc u'' v'' ∧
    Twin.Fit t u' ∧ Twin.Fit t v' ∧ Twin.Fit y u'' ∧ Twin.Fit y v'' ∧
    (∀h,stream p s.pc h x z m u.length=u'.map (Twin.hit (axis p s.pc))) ∧
    tape p s.pc g single x z m u.length=u''.map (Twin.hit (axis p t.pc)) := by
  have l : p s.pc≠.halt := by intro k;rw [k] at e;contradiction
  have h : p (Pair.dest p s.pc (tested p s))≠.halt := by
    rw [Pair.chosen]
    intro k;rw [k] at f;contradiction
  obtain ⟨i,j,k⟩ := pass p a b e
  obtain ⟨r,t,m⟩ := pass p j k f
  refine ⟨i,by rw [i];exact r,j,k,t,m,fun y => bitmap y d l,?_⟩
  have g := displayed (tested p s) (single:=Pair.same p s.pc (tested p s)) d e h
    (fun a => of_decide_eq_true a)
  rw [nextAxis,Pair.chosen] at g
  exact g

end Rule30.TrackSpool.Duo.Twins.Path.Mark
