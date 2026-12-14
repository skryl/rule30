import Rule30.DispatchStart
import Rule30.DispatchLoad
import Rule30.DispatchZero
import Rule30.DispatchOne
import Rule30.DispatchOther

/-!
The carried address determines which of the two physical options
becomes the next address. Each chosen result is available to all
subsequent records. The same statement holds at every entry on the
unmodified orbit.
-/
namespace Rule30.Rotor.Front.Pair.Dispatch
open Ruler

set_option maxRecDepth 12000
set_option maxHeartbeats 50000000

theorem certifiedLoad (s d : Bool) : LoadOk s d := by
  cases s <;> cases d
  · exact Leg0.pass
  · exact Leg2.pass
  · exact Leg1.pass
  · exact Leg3.pass

theorem certifiedChoose (s d b g : Bool) : ChooseOk s d b g := by
  cases s <;> cases d <;> cases b <;> cases g
  · exact Leg4.pass
  · exact Leg5.pass
  · exact Leg6.pass
  · exact Leg7.pass
  · exact Leg12.pass
  · exact Leg13.pass
  · exact Leg14.pass
  · exact Leg15.pass
  · exact Leg8.pass
  · exact Leg9.pass
  · exact Leg10.pass
  · exact Leg11.pass
  · exact Leg8.pass
  · exact Leg9.pass
  · exact Leg10.pass
  · exact Leg11.pass

def execute (p : Plan) (offset : Nat) (s : Bool) : Nat → Bool
  | 0 => s
  | n+1 => select (execute p offset s n) (p (offset+n)).2 (p (offset+n)).1

def address (p : Plan) (s : Bool) := execute p 0 s

def date (n : Nat) := 687+2340*n
def site (n : Nat) : Int := -614*(n:Int)

def checkpoint (x : Row) (n : Nat) := shift (frame x (date n)) (1769-2954*n)

theorem enter0 (p : Plan) (s : Bool) : checkpoint (computer p s) 0=frame (seed p s) 687 := by
  rw [checkpoint,computer,move]
  funext j
  rw [shift,shift,show j+(1769-2954*↑(0:Nat))+ -1769=j by omega];rfl

private theorem twice (y : Row) :
    advance (advance y)=shift (frame y 2340) (-2954) := by
  rw [advance,advance,move,← add]
  funext j
  rw [shift,shift,show j+ -1477+ -1477=j+ -2954 by omega];rfl

theorem after (x : Row) (n : Nat) :
    checkpoint x (n+1)=advance (advance (checkpoint x n)) := by
  rw [twice,checkpoint,checkpoint,move,← add,show date (n+1)=date n+2340 by unfold date;omega]
  funext j
  rw [shift,shift,shift,
      show j+(1769-2954*↑(n+1:Nat))=j+ -2954+(1769-2954*n) by omega]

variable {p : Plan} {s : Bool} {n : Nat} {x : Row}

theorem Active.pass (a : Active p (2*n) (true,s) x) :
    Active p (2*(n+1)) (true,select s (p n).2 (p n).1) (advance (advance x)) :=
  (a.load (certifiedLoad _ _)).2.natural (certifiedChoose _ _)

theorem ready (p : Plan) (s : Bool) (n : Nat) :
    Active p (2*n) (true,address p s n) (checkpoint (computer p s) n) := by
  induction n with
  | zero => rw [enter0];exact start _ _
  | succ n ih =>
    rw [after,address,execute,Nat.zero_add]
    exact ih.pass

theorem future (h : Active p (2*n) (true,s) x) (k : Nat) :
    Active p (2*(n+k)) (true,execute p n s k)
      (shift (frame x (2340*k)) (-2954*k)) := by
  induction k with
  | zero =>
    simpa only [Nat.mul_zero,Nat.add_zero,execute,origin,Int.ofNat_zero,Int.mul_zero,
      show shift x 0=x by funext j; simp [shift]] using h
  | succ k ih =>
    have f := ih.pass
    rw [twice,move,← add,← Nat.mul_succ] at f
    rw [execute,← Nat.add_assoc]
    have a (z : Row) :
        shift z (-2954*↑(k+1:Nat))=shift (shift z (-2954*k)) (-2954) := by
      funext j
      rw [shift,shift,shift]
      congr 1
      omega
    rw [a];exact f

theorem clock (x : Row) (n t : Nat) (j : Int) :
    frame (checkpoint x n) t j=run x (date n+t) (j+2456+site n+t) := by
  rw [checkpoint,move,shift,← add,frame]
  congr 1
  unfold date site
  omega

theorem middle (x : Row) (n t : Nat) (j : Int) :
    frame (advance (checkpoint x n)) t j=run x (date n+1170+t) (j+2149+site n+t) := by
  rw [advance,move,shift,← add,clock,← Nat.add_assoc]
  congr 1
  omega

private theorem align {x : Row} {t u : Nat} {i j : Int} {v : Bool}
    (h : run x t i=v) (time : t=u) (place : i=j) : run x u j=v := by
  rw [← time,← place];exact h

theorem orbit (p : Plan) (s : Bool) (n : Nat) :
    let x := computer p s
    let t := date n
    let j := site n
    let a := address p s n
    let d := (p n).1
    let g := (p n).2
    run x t (j+34)=a ∧ run x t (j-7)=d ∧
    run x (t+1170) (j-307)=(a || !d) ∧ run x (t+1170) (j-273)=(a || d) ∧
    run x (t+1230) (j-322)=false ∧ run x (t+1230) (j-321)=false ∧
    run x (t+1230) (j-320)=(a || d) ∧
    run x (t+1231) (j-321)=(a || d) ∧ run x (t+1231) (j-322)=g ∧
    run x (t+1231) (j-312)=a ∧ run x (t+2340) (j-580)=select a g d := by
  have h := ready p s n
  obtain ⟨raw,m⟩ := h.load (certifiedLoad _ _)
  have a := h.1.read.2
  have u := m.1.read
  have z := m.written
  have e := h.pass.1.read.2
  rw [← after] at e
  rw [← origin (checkpoint _ n),clock] at raw a
  rw [← origin (advance _),middle,middle] at u
  unfold Written at z
  simp only [middle] at z
  rw [← origin (checkpoint _ (n+1)),clock] at e
  dsimp only
  simp only [Nat.add_zero,Int.ofNat_zero,Int.add_zero] at raw a u e
  obtain ⟨b,c,f,r,g,t⟩ := z
  exact ⟨align a rfl (by omega),align raw rfl (by omega),
    align u.1 rfl (by omega),align u.2 rfl (by omega),
    align b rfl (by omega),align c rfl (by omega),align f rfl (by omega),
    align r rfl (by omega),align g rfl (by omega),align t rfl (by omega),
    align e (by unfold date;omega) (by unfold site;omega)⟩

end Rule30.Rotor.Front.Pair.Dispatch
