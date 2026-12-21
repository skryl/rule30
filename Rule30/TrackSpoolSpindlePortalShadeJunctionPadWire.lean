import Rule30.TrackSpoolSpindlePortalShadeJunctionPadStage

/-!
Fixed time-zero fields at every visit. An input selects a template
from the 15 possible launch phases. The following processor and
spacer do not depend on any data bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Junction
variable {x s : Tape} {n i j k : Nat} {a b c : Bool}
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
namespace Pad
variable {t r m : Nat} {v : List Op} {w : List Bool}
open Binary.Field (script late)
variable {f : Query}

def tile (t : Nat) (b : Bool) := Repeat.unscan (pulse.take (t%15)) (Binary.Field.bits b).testBit
def tiles (t : Nat) : List Bool → Tape → Tape
  | [],s => s
  | b::w,s => Rec.concat (tile t b) 713 (tiles t w s)
def bundle (t m : Nat) (f : Query) (s : Tape) :=
  Repeat.unscan (period t) (late m (transfer f (stock (boundary t m) s)))

theorem packed (t : Nat) (w : List Bool) (s : Tape) :
    Repeat.unscan (period t) (Binary.Field.line w s)=tiles t w (Repeat.unscan (period t) s) := by
  have concat (u v : Trace) (s : Tape) :
      Repeat.unscan (u++v) s=Repeat.unscan v (Repeat.unscan u s) := by
    induction u generalizing s with
    | nil => rfl
    | cons a u ih => rw [List.cons_append,Repeat.unscan,ih,Repeat.unscan]
  have e (s : Tape) : Repeat.unscan (pulse.take (t%15)) (Binary.Field.line w s)=
      tiles t w (Repeat.unscan (pulse.take (t%15)) s) := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [Binary.Field.line,Race.Guard.Stable.unpack
        (Race.Guard.Stable.part (Binary.Field.steadyBit b) _),ih,tiles,tile]
  rw [period,concat,concat,Binary.Field.multiple,e]

theorem wire (h : Ready x t n i (stage t w f s)) :
    drop x n=tiles t w (bundle t w.length f s) := by
  rw [h.raw,stage,Binary.Field.loaded,packed]
  rfl

def Fixed (a : Tape → Tape) (d : Nat) : Prop :=
  ∀{m : Nat} {x y : Tape},(∀j<m,x j=y j) → ∀j<d+m,a x j=a y j

namespace Fixed
theorem head (p : Tape) (d : Nat) : Fixed (Rec.concat p d) d := by
  intro m x y h j l
  rw [Rec.concat,Rec.concat]
  split
  · rfl
  exact h _ (by omega)

theorem scan (u : Trace) : Fixed (Repeat.unscan u) 0 := by
  intro m x y h j l
  exact Zero.Cycle.undo h u j (by omega)

theorem comp {u v : Tape → Tape} {a b : Nat} (h : Fixed u a) (l : Fixed v b) :
    Fixed (fun s=>u (v s)) (a+b) := by
  intro m x y e j g
  exact h (l e) j (by omega)

theorem plate (p : Tape) (d : Nat) (u : Trace) :
    Fixed (fun s=>Rec.concat p d (Repeat.unscan u s)) d :=
  comp (head p d) (scan u)

theorem active (f : Query) : Fixed (transfer f) 1064 :=
  comp (plate (Shade.plate false).testBit 89 (train carrier [] 4))
    (comp (plate Junction.plate.testBit 39 pre.reverse)
    (comp (plate (word (choose f)).testBit 9 endWord.reverse)
    (comp (plate (mode f).word.testBit 19 (pulse.take 4))
    (comp (plate Race.minus 713 (train pulse [] 33))
      (plate (Race.Guard.bits false).testBit 195 (train pulse [] 9))))))

theorem lane (w : List Bool) : Fixed (Binary.Field.line w) (713*w.length) := by
  induction w with
  | nil => exact fun h _ l=>h _ (by simp at l;assumption)
  | cons b w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact comp (head (Binary.Field.bits b).testBit 713) ih

theorem spacer (t : Nat) : Fixed (stock t) (span t) := by
  have z : stock t=fun s=>Binary.Field.line (zeros (repeats t))
      (Repeat.unscan (train pulse [] (33*(zeros (repeats t)).length)) s) := by
    funext s
    rw [stock,Binary.Field.loaded,late_eq]
  rw [z,show span t=713*(zeros (repeats t)).length+0 by simp [span,zeros]]
  intro m x y e j g
  exact comp (lane (zeros (repeats t))) (scan (train pulse [] (33*(zeros (repeats t)).length))) e j g

theorem sealed (t m : Nat) (f : Query) : Fixed (bundle t m f) (1064+span (boundary t m)) := by
  have l : Fixed (late m) 0 := by
    rw [show late m=Repeat.unscan (train pulse [] (33*m)) from funext (late_eq m)]
    intro r x y e j g
    exact scan _ e j g
  rw [show 1064+span (boundary t m)=0+(0+(1064+span (boundary t m))) by omega]
  intro r x y e j g
  exact comp (scan (period t)) (comp l (comp (active f) (spacer (boundary t m)))) e j g
end Fixed

theorem sealed (h : Ready x t n i (stage t w f s)) :
    ∀j<1064+span (boundary t w.length),
      x (port n w.length+j)=bundle t w.length f (fun _=>false) j := by
  have q (w : List Bool) (s : Tape) : drop (tiles t w s) (713*w.length)=s := by
    induction w with
    | nil => funext j;simp [drop,tiles]
    | cons b w ih =>
      rw [tiles,List.length_cons,Nat.mul_succ,Nat.add_comm,Rec.split,Rec.tail,ih]
  have g : drop x (port n w.length)=bundle t w.length f s := by
    rw [port,Rec.split,wire h,q]
  intro j l
  exact (congrFun g j).trans (@Fixed.sealed t w.length f 0 s (fun _=>false) (fun _ p=>by omega) j l)

end Pad
end Junction
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
