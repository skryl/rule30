import Rule30.CompassCable
import Rule30.CompassSchedule

/-!
An arbitrary finite train of raw signed Toffoli stages. At the end of
each stage the target is the next remote input. Every bit of the
unread train, including its literal operands and launchers, is restored
at the same instant. Both exterior half-lines are arbitrary.

The time and distance bounds are large. They use period doubling for
every remaining physical cell, including the periodic spacers.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ribbon.Train
open Ruler Cargo
open Port.Schedule (atTime)

structure Stage where
  negative : Bool
  side : Bool
  target : Bool
  deriving DecidableEq

def Stage.apply (o : Stage) (b : Bool) :=
  o.target ^^ (o.side && (o.negative ^^ b))

def value : List Stage → Bool → Bool
  | [], b => b
  | o::p, b => value p (o.apply b)

def scale (n : Nat) := (n+1)/4

def width : List Stage → Nat
  | [] => 0
  | _::p => Cargo.span (scale (width p)) + width p

def depth (p : List Stage) := scale (width p)
def jump (p : List Stage) := Cargo.span (depth p)
def ticks (p : List Stage) := Cargo.duration (depth p)

def cost : List Stage → Nat
  | [] => 0
  | _::p => ticks p + cost p

theorem width.cons (o : Stage) (p : List Stage) : width (o::p)=jump p+width p := rfl

theorem depth.enough (p : List Stage) : width p≤4*depth p+2 := by
  unfold depth scale
  omega

theorem jump.wide (p : List Stage) : 750≤jump p := span.wide _

def block (o : Stage) (p : List Stage) (j : Int) :=
  if j=0 then o.target else if j=1 then o.side else
    Cargo.patch o.negative (j+Cargo.base (Cargo.count (depth p)))

def strip : List Stage → Row
  | [] => fun _ => false
  | o::p => fun j =>
      if j< -↑(jump p) then strip p (j+jump p)
      else block o p (j+jump p)

def Loaded (x : Row) (p : List Stage) :=
  ∀ j : Int, -↑(width p)≤j → j<0 → x j=strip p j

def compile (p : List Stage) (b : Bool) (outer : Row) : Row := fun j =>
  if j=0 then b else if -↑(width p)≤j ∧ j<0 then strip p j else outer j

theorem compile.loaded (p : List Stage) (b : Bool) (z : Row) :
    Loaded (compile p b z) p := by
  intro j lo hi
  rw [compile,if_neg (by omega),if_pos ⟨lo,hi⟩]

theorem compile.input (p : List Stage) (b : Bool) (z : Row) :
    compile p b z 0=b := if_pos rfl

theorem compile.exterior (p : List Stage) (b : Bool) (z : Row) (j : Int)
    (out : j< -↑(width p) ∨ 0<j) : compile p b z j=z j := by
  rw [compile,if_neg (by omega),if_neg (by omega)]

variable {x : Row} {p q : List Stage} {o : Stage}

theorem Loaded.block (h : Loaded x (o::p)) (j : Int) (lo : 0≤j) (hi : j<jump p) :
    shift x (-↑(jump p)) j=Train.block o p j := by
  rw [shift,h _ (by rw [width.cons];omega) (by omega),strip]
  dsimp only
  rw [if_neg (by omega),
    show j+ -↑(jump p)+↑(jump p)=j by omega]

theorem Loaded.tail (h : Loaded x (o::p)) :
    Loaded (shift x (-↑(jump p))) p := by
  intro j lo hi
  rw [shift,h _ (by rw [width.cons];omega) (by omega),strip]
  dsimp only
  rw [if_pos (by omega),
    show j+ -↑(jump p)+↑(jump p)=j by omega]

theorem Loaded.wired (h : Loaded x (o::p)) :
    Wired (shift x (-↑(jump p))) o.negative (depth p) := by
  intro j lo hi
  rw [h.block _ (by omega) hi,Train.block,if_neg (by omega),if_neg (by omega)]

def after (x : Row) (p : List Stage) := atTime x (ticks p) (jump p)

/-- The value produced at the end of a stage is already at the input
of the next stage. Its raw neighbour and all unconsumed input survive. -/
theorem Loaded.next (h : Loaded x (o::p)) :
    after x p 0=o.apply (x 0) ∧ after x p 1=o.side ∧ Loaded (after x p) p := by
  have t := h.wired.fire
  have w := jump.wide p
  have a : shift x (-↑(jump p)) 0=o.target := h.block 0 (by decide) (by omega)
  have b : shift x (-↑(jump p)) 1=o.side := h.block 1 (by decide) (by omega)
  have c : shift x (-↑(jump p)) (Cargo.span (depth p))=x 0 := by
    rw [shift,jump]
    congr 1
    omega
  have e : after x p=frame (shift x (-↑(jump p))) (Cargo.duration (depth p)) :=
    (move _ _ _).symm
  rw [e]
  refine ⟨?_,t.control.trans b,?_⟩
  · rw [t.target,a,b,c]
    rfl
  intro j lo hi
  have l := depth.enough p
  rw [t.memory _ (by omega) hi,h.tail _ lo hi]

def view (x : Row) (u p : List Stage) :=
  atTime x (cost (u++p)-cost p) (width (u++p)-width p)

private theorem monotone (u p : List Stage) :
    cost p≤cost (u++p) ∧ width p≤width (u++p) := by
  induction u with
  | nil => simp
  | cons o u ih =>
    rw [List.cons_append,cost,width.cons]
    omega

theorem view.cons (x : Row) (o : Stage) (u p : List Stage) :
    view x (o::u) p=view (after x (u++p)) u p := by
  have h := monotone u p
  unfold view after
  rw [List.cons_append,cost,width.cons,←Port.Schedule.join]
  rw [Nat.add_sub_assoc h.1,Nat.add_sub_assoc h.2]

/-- At every cut of this *one* orbit, the register is the computed
prefix value and the unread suffix is present literally. -/
theorem Loaded.execute (h : Loaded x (q++p)) :
    view x q p 0=value q (x 0) ∧ Loaded (view x q p) p := by
  induction q generalizing x with
  | nil =>
    simp only [view,List.nil_append,Nat.sub_self,Port.Schedule.zero,value]
    exact ⟨True.intro,h⟩
  | cons o q ih =>
    have a := h.next
    have r := ih a.2.2
    rw [view.cons,value,←a.1]
    exact r

theorem Loaded.final (h : Loaded x p) :
    run x (cost p) (↑(cost p)-↑(width p))=value p (x 0) := by
  have e := (Loaded.execute (q:=p) (p:=[]) (x:=x) (by simpa using h)).1
  simpa only [view,List.append_nil,cost,width,Nat.sub_zero,Port.Schedule.site,Int.add_zero] using e

theorem compile.execute (u p : List Stage) (b : Bool) (z : Row) :
    view (compile (u++p) b z) u p 0=value u b ∧
    Loaded (view (compile (u++p) b z) u p) p := by
  simpa only [input] using (loaded (u++p) b z).execute

theorem compile.final (p : List Stage) (b : Bool) (z : Row) :
    run (compile p b z) (cost p) (↑(cost p)-↑(width p))=value p b := by
  simpa only [input] using (loaded p b z).final

end Rule30.Rotor.Front.Pair.Compass.Ribbon.Train
