import Rule30.TrackSpoolQuotientLinkMachine
import Rule30.Pulse

/-!
Both complete masks recur on the same ordinary trajectory. All
positions use one input-independent period for a given width. Each
return is a translation by the elapsed time, not a stationary replay.
-/
namespace Rule30.TrackSpool.Quotient.Link.Memory
open Ruler (frame)
open LampStop.Octave (origin)

def cutoff (n : Nat) := (start n+305).toNat
def reach (n : Nat) := cutoff n+duration n
def depth (n : Nat) := (-origin (duration n) 0).toNat+duration n+2452
def period (n : Nat) := Pulse.delay (reach n) (depth n)
def visit (x : Row) (n m : Nat) := frame x (period n*m)

theorem blank (w : Tape) : Pulse.Blank (board w) (cutoff w.length) := by
  intro i h
  exact (outside w).2 i (by unfold cutoff at h;omega)

theorem room (w : Tape) : Pulse.Blank (board w) (reach w.length) := by
  intro i h
  exact blank w i (by unfold reach at h;omega)

theorem same {x : Row} {n : Nat} (e : Pulse.Blank x (reach n)) (m : Nat) :
    ∀i≥ -(depth n:Int),visit x n m i=x i := by
  induction m with
  | zero => simp [visit,Ruler.origin]
  | succ m ih =>
    intro i l
    rw [visit,Nat.mul_succ]
    have p := Pulse.periodic e (period n*m) (depth n) i l
    exact p.trans (ih i l)

theorem translate (x : Row) (n m t : Nat) (j : Int) :
    run (visit x n m) t j=run x (period n*m+t) (j+↑(period n*m:Nat)) := by
  have e := congrFun (Ruler.add x (period n*m) t) (j-↑t)
  rw [frame,frame,show j-↑t+↑(period n*m+t:Nat)=j+↑(period n*m:Nat) by omega,
    show j-↑t+↑t=j by omega] at e
  exact e.symm

theorem cycle {x : Row} {n : Nat} (e : Pulse.Blank x (reach n))
    (m t : Nat) (j : Int) (l : -(depth n:Int)≤j-↑t) :
    run (visit x n m) t j=run x t j := by
  exact light_cone (fun i h _ => same e m i (by omega))

def time (f : Bool) (n i : Nat) := 3552*(8*n+120)+(866688*i+delay f)
def loc (f : Bool) (n i : Nat) := origin (duration n) (244*(4*n)+120)-298656*↑i-gap f

theorem bound (f : Bool) (n i : Nat) (h : i<4*n) :
    time f n i≤duration n ∧ -(depth n:Int)≤loc f n i-↑(time f n i:Nat) := by
  have u : time f n i≤duration n := by
    cases f <;> simp only [time,delay,if_true,Bool.false_eq_true,if_false,duration,slots] <;> omega
  have l : origin (duration n) 0≤loc f n i := by
    cases f <;> simp only [loc,gap,if_true,Bool.false_eq_true,if_false,origin] <;> omega
  exact ⟨u,by unfold depth;omega⟩

theorem address (x : Row) (f : Bool) (n i : Nat) (h : i<4*n) :
    (mask f x n)[i]?=some (run x (time f n i) (loc f n i)) := by
  rw [mask,sites _ _ _ _ _ h,←run_add]
  rfl

theorem later (w : Tape) (f : Bool) (m i : Nat) (h : i<4*w.length) :
    (mask f (board w) w.length)[i]?=some
      (run (board w) (period w.length*m+time f w.length i)
        (loc f w.length i+↑(period w.length*m:Nat))) := by
  rw [←translate,cycle (room w) _ _ _ (bound f _ i h).2,address _ _ _ _ h]

theorem length (f : Bool) (x : Row) (j : Int) (n : Nat) : (read f x j n).length=n := by
  induction n generalizing x j with
  | zero => rfl
  | succ n ih => rw [read,List.length_cons,ih]

theorem repeated (w : Tape) (f : Bool) (m : Nat) :
    mask f (visit (board w) w.length m) w.length=axis f (enter w) (strip w) := by
  rw [←physical]
  apply List.ext_getElem?
  intro i
  by_cases e : i<4*w.length
  · rw [address _ _ _ _ e,address _ _ _ _ e,cycle (room w) _ _ _ (bound f _ i e).2]
  rw [mask,mask,List.getElem?_eq_none (by rw [length];omega),List.getElem?_eq_none (by rw [length];omega)]

end Rule30.TrackSpool.Quotient.Link.Memory
