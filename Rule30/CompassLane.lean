import Rule30.CompassSchedule

/-!
A finite prefix followed by the inverse of a clean stock boundary
can deliver any continuation to any positive result. Distance and
time need only preserve the stock phase.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Line
open Motion (Tape Left)
open Ruler
open FiniteDriver (Machine)
open Dispatch (makeColumn)
open Schedule (atTime)

def install (p x : Row) : Row := fun j => if j<0 then p j else x j

def column (t r : Nat) (w : Tape) : Nat → Tape
  | 0 => fun k => stock k (-(r:Int)+1)
  | 1 => fun k => stock k (-(r:Int))
  | d+2 => makeColumn t (w d) (column t r w (d+1)) (column t r w d)

def load (p : Row) (t r : Nat) (w : Tape) (d : Nat) :=
  if d<r then p (-1-d) else column t r w (d-r+2) 0

def machine (p : Row) (t r : Nat) :=
  (Machine.delay (fun d => p (-1-d)) r).comp
    (Driver.rewind (fun k => stock k (-(r:Int))) (fun k => stock k (-(r:Int)+1)) t)

theorem delayed (p : Row) (t r : Nat) (pos : 0<r) : (machine p t r).delayed :=
  (Machine.delay_pos _ pos).comp _

theorem machine_eq (p : Row) (t r : Nat) (w : Tape) : (machine p t r).run w=load p t r w := by
  have e := Driver.realize (column t r w) w t (fun i => by rw [column])
  rw [show column t r w 0=(fun k => stock k (-(r:Int)+1)) by rw [column],
    show column t r w 1=(fun k => stock k (-(r:Int))) by rw [column]] at e
  rw [machine,Machine.combine,e]
  funext d
  rw [Machine.delay_ok,load]

variable {p x : Row} {t r s c d : Nat} {w : Tape}

def Active (p : Row) (t r c : Nat) (w : Tape) (x : Row) := Ready c (load p t r w) x

theorem Active.same (h : Active p t r c w x) (k : Nat) (j : Int) (lo : -(r:Int)≤j) :
    frame x k j=frame (install p x) k j := by
  apply Ruler.same (a:=-(r:Int)) _ _ _ lo
  intro i hi
  rw [install]
  split
  · have e := h.2 (-1-i).toNat
    rwa [show (-1:Int)-↑(-1-i).toNat=i by omega,load,if_pos (by omega),
      show (-1:Int)-↑(-1-i).toNat=i by omega] at e
  rfl

theorem Active.track (h : Active p t r c w x) (edge : Clean (install p x) 0 t (-(r:Int)))
    (le : s≤t) (i : Nat) : frame x s (-(r:Int)-1-i)=column t r w (i+2) s := by
  induction s generalizing i with
  | zero =>
    rw [origin,show -(r:Int)-1-i= -1-↑(r+i:Nat) by omega,h.2,load,if_neg (by omega),
      show r+i-r=i by omega]
  | succ s ih =>
    have prev (j : Nat) : frame x s (-(r:Int)+1-j)=column t r w j s := by
      match j with
      | 0 => rw [Int.natCast_zero,Int.sub_zero,h.same _ _ (by omega),edge _ (by omega) _ (by omega),
          Nat.zero_add,column]
      | 1 => rw [Int.natCast_one,Int.add_sub_cancel,h.same _ _ (by omega),edge _ (by omega) _ (by omega),
          Nat.zero_add,column]
      | j+2 =>
        rw [show -(r:Int)+1-↑(j+2:Nat) = -↑r-1-j by omega]
        exact ih (by omega) j
    rw [add,tick,ih (by omega),show -(r:Int)-1-i+1= -↑r+1-↑(i+1:Nat) by omega,
      show -(r:Int)-1-i+2= -↑r+1-i by omega,prev,prev]
    conv => rhs;rw [column,Dispatch.makeColumn.step _ _ _ _ (by omega)]
    rw [column]

theorem Active.next (h : Active p t r c w x) (pos : d≠0)
    (phase : (11*(t:Int)-r)%101=0)
    (lane : Lane .right (frame (install p x) t) t (gap d-r))
    (edge : Clean (install p x) 0 t (-(r:Int))) :
    Ready d w (atTime x t r) := by
  have step (j : Int) (lo : 0≤j) :
      atTime x t r j=frame (install p x) t (j-r) := by
    rw [atTime,shift,show j+ -↑r=j-r by omega,h.same _ _ (by omega)]
  have g := gap_nonneg d
  refine ⟨⟨?_,?_,?_⟩,fun i => ?_⟩
  · intro j lo hi
    rw [step _ lo,lane.early _ (by omega),stock,stock]
    apply bit.same
    omega
  · rw [form,if_neg pos]
    intro i hi
    rw [step _ (by omega),show gap d+i-r=gap d-r+i by omega]
    exact lane.2.1.1 i hi
  · rw [form,if_neg pos]
    exact ⟨0,by decide,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  rw [atTime,shift,show (-1:Int)-i+ -↑r= -↑r-1-i by omega,
      h.track edge (Nat.le_refl _),column,Dispatch.makeColumn.end_at]

end Rule30.Rotor.Front.Pair.Compass.Port.Line
