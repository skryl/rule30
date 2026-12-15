import Rule30.DoubleTapeStrideRigid
import Rule30.TwoFiveFromRay

/-!
The inverse construction. An arbitrary lower continuation can be
installed before choosing the count or the upper continuation. The
three examples have the same physical displacement but different
durations. They implement passive shifts, with a positive-input
precondition for subtraction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Stride
open Ruler Routing.Op Two.Feedback.Five
set_option Elab.async false

variable {x y : Row} {t w c d k : Nat}

theorem clear {j : Int} (l : ∀ i<j, x i=y i)
    (edge : ∀ u<t, ∀ i : Int, j≤i → i<j+2 → frame x u i=frame y u i) :
    ∀ u≤t, ∀ i<j, frame x u i=frame y u i := by
  intro u
  induction u with
  | zero => intro _;rwa [Ruler.origin,Ruler.origin]
  | succ u ih =>
    intro le i hi
    have eq (p : Int) (hp : p<j+2) : frame x u p=frame y u p := by
      by_cases small : p<j
      · exact ih (by omega) p small
      exact edge u (by omega) p (by omega) hp
    rw [Ruler.add,Ruler.add,tick,tick,eq _ (by omega),eq _ (by omega),eq _ (by omega)]

def feed (k w : Nat) (y : Row) : Row := FromRay.install (stock 0) (-↑w) (10*k) y

theorem feed.high (h : LeftEq x (feed k w y)) (u : Nat) (i : Int) (lo : -↑w≤i) :
    frame x u i=frame (source x) u i := by
  apply same (a:=-↑w) _ u i lo
  intro j l
  by_cases small : j<0
  · rw [h j small,feed,FromRay.high _ _ _ _ j l,source,if_pos small]
  exact (source.high _ _ (by omega)).symm

theorem feed.quiet (h : LeftEq x (feed k w y)) (a : Data x c)
    (ok : w+101*c=9*k+101*d) :
    ∀ u≤10*k, ∀ i< -↑w, frame x u i=frame (feed k w y) u i := by
  apply clear (fun i hi => h i (by omega))
  intro u hu i lo hi
  have clean := (a.filled.right k).2 u hu i (by unfold base;omega)
  have near := same (FromRay.high (stock 0) (-↑w) (10*k) y) u i lo
  rw [feed.high h _ _ lo,clean,feed,near,phase]

theorem feed.shift (h : LeftEq x (feed k w y)) (a : Data x c)
    (ok : w+101*c=9*k+101*d) :
    LeftEq (Guarded.after x (10*k) w) y ∧ Data (Guarded.after x (10*k) w) d := by
  have e := (a.filled.right k).1
  have shift : base c-9*k=base d-↑w := by unfold base;omega
  have p : Sync (10*k) w := by unfold Sync;omega
  refine ⟨?_,?_,head ?_⟩
  · intro i hi
    rw [Guarded.after,Front.shift,feed.quiet h a ok _ (Nat.le_refl _) _ (by omega),
      feed,FromRay.low _ _ _ _ _ (by omega),show i+ -↑w- -↑w=i by omega]
  · intro i lo hi
    rw [Guarded.after,Front.shift,feed.high h _ _ (by omega),e.early _ (by omega),
      Nat.zero_add,p.phase,show i+ -↑w+↑w=i by omega]
  intro i hi
  have := base.pos d
  rw [Guarded.after,Front.shift,feed.high h _ _ (by omega),
    show base d+↑i+ -↑w=base c-9*↑k+i by omega]
  exact e.2.1.1 i hi

theorem inc (h : LeftEq x (feed 221 2090 y)) (a : Data x c) :
    LeftEq (Guarded.after x (10*221) 2090) y ∧ Data (Guarded.after x (10*221) 2090) (c+1) :=
  feed.shift h a (d:=c+1) (by omega)

theorem hold (h : LeftEq x (feed 120 1080 y)) (a : Data x c) :
    LeftEq (Guarded.after x (10*120) 1080) y ∧ Data (Guarded.after x (10*120) 1080) c :=
  feed.shift h a (d:=c) (by omega)

theorem dec (h : LeftEq x (feed 19 70 y)) (a : Data x (c+1)) :
    LeftEq (Guarded.after x (10*19) 70) y ∧ Data (Guarded.after x (10*19) 70) c :=
  feed.shift h a (d:=c) (by omega)

theorem feed.read (h : LeftEq x (feed k w y)) (a : Data x c)
    (ok : w+101*c=9*k+101*d) (cursor : 10*k=w+120) :
    run x (10*k) 219=decide (d≠0) ∧ run x (10*k) 220=true := by
  have e := (feed.shift h a ok).2.read
  rwa [Guarded.after,Front.shift,frame,Front.shift,frame,
    show (99:Int)+ -↑w+↑(10*k:Nat)=219 by omega,
    show (100:Int)+ -↑w+↑(10*k:Nat)=220 by omega] at e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Stride
