import Rule30.ForwardLoomPivotCrossing

/-! Separate the operands explicitly. The first chooses an initial
upper row, a positive stride and a post-installation frame. The
middle block contributes only a count of ordinary forward strides. -/
namespace Rule30.ForwardLoom.Pivot
open Rotor.Front.Pair.Compass.Queue (body)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock comparison)
open Ruler (frame)

def origin (n i : Nat) := phase n i+2^(3*span n i)*(2^(108*scale n)*body (endRun i))
def stride (n i : Nat) := period n*2^(3*span n i)
def source (n i : Nat) := (panel n).row (rate n*origin n i)
def operand2 (n j : Nat) := body (core n j)
def fieldAt (n i z : Nat) : Row := fun p =>
  frame (source n i) (stride n i*z) (p+(mount n).shift)

variable (n : Nat) {s : Bits} {i j : Nat}

theorem split (i : Nat) (b : j≤n) :
    initial n i (tail n i j)=origin n i+2^(3*span n i)*operand2 n j := by
  rw [initial,rank,tail,Rotor.Front.Pair.Compass.Queue.append,coreSize n b,
    show 3*(36*scale n)=108*scale n by omega,Nat.mul_add,origin,operand2]
  omega

theorem staged (i : Nat) (b : j≤n) :
    (mount n).source (rate n*initial n i (tail n i j))=fieldAt n i (operand2 n j) := by
  funext p
  unfold Spark.Mount.source fieldAt
  change (panel n).row _ _=_
  rw [split n i b,Nat.mul_add,Clock.add,dyadic,source,stride,period]
  rw [Nat.mul_assoc,Nat.mul_assoc]

theorem operands (h : valid n i s) (l : i≤n) (b : j≤n) :
    code.row (input n i j s)=
      frame (Rotor.Front.Pair.Compass.Queue.Flare.Key.load (fieldAt n i (operand2 n j))
        (total n) (Rotor.Front.Pair.Compass.Queue.Flare.Focus.station (total n)) true)
        (elapsed n i (pre s)) := by
  rw [installed n h l b,board,baseRow,Spark.Mount.physical,staged n i b];rfl

theorem uniqueTime {m : Nat} {r : Bits} (h : valid n i s) (l : i≤n)
    (a : valid n m r) (b : m≤n)
    (e : elapsed n i (pre s)=elapsed n m (pre r)) : i=m ∧ s=r := by
  have p := Nat.eq_of_mul_eq_mul_left (positive n) e
  rw [nominal n (width n h),nominal n (width n a)] at p
  have g : full n i s=full n m r := by
    apply (comparison 0 _ _).mp
    rw [full,full,input,input,p]
  have c := parsed n h l i
  rw [full,full] at g
  rw [g,parsed n a b m] at c
  subst m
  have v : pre s=pre r := by
    rw [input,input] at g;exact List.append_cancel_right g
  have f : flags s=flags r := Cadence.injective v
  have pr (t : Bits) : (flags t).map (fun x => (x.1,x.2.1))=t := by
    rw [flags,List.map_map];exact List.map_id _
  exact ⟨rfl,by rw [←pr s,f,pr]⟩

theorem distinct {m : Nat} {r : Bits} (h : valid n i s) (l : i≤n)
    (a : valid n m r) (b : m≤n) (e : i≠m ∨ s≠r) :
    ticks n i (pre s)≠ticks n m (pre r) ∧ pin n i (pre s)≠pin n m (pre r) ∧
    report n i (pre s)≠report n m (pre r) := by
  have d : elapsed n i (pre s)≠elapsed n m (pre r) := by
    intro q
    obtain ⟨u,v⟩ := uniqueTime n h l a b q
    exact e.elim (fun z => z u) (fun z => z v)
  have w := sum n (width n h) l
  have x := sum n (width n a) b
  have y := shape n i _ (width n h) l
  have z := shape n m _ (width n a) b
  omega

end Rule30.ForwardLoom.Pivot
