import Rule30.CompassNand

/-!
A growth or switch instruction can be followed by any prepared
tape. The continuation need not already be a Compass program.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port
open Ruler
open Motion (Tape Left)
open Dispatch (makeColumn)

def spool (w : Tape) : Nat → Nat → Bool
  | 0 => fun t => stock t (-939)
  | 1 => fun t => stock t (-940)
  | d+2 => makeColumn 820 (w d) (spool w (d+1)) (spool w d)

def pass (v : Bool) (w : Tape) (d : Nat) :=
  if d<940 then card v d else spool w (d-940+2) 0

def installed (x : Row) (v : Bool) : Row := fun j =>
  if j<0 then material (fun _ => v) 0 (-1-j).toNat else x j

variable {v : Bool} {c : Nat} {w : Tape} {x : Row}

theorem install (h : Record c x) (v : Bool) :
    Active (fun _ => v) 0 c (installed x v) := by
  refine ⟨h.copy (fun _ hi => if_neg (by omega)),fun d => ?_⟩
  rw [installed,if_pos (by omega),show (-1-(-1-(d:Int))).toNat=d by omega]

theorem Ready.copy (h : Ready c (pass v w) x) (t : Nat) (j : Int) (lo : -940≤j) :
    frame x t j=frame (installed x v) t j := by
  apply Ruler.same (a:= -940) _ _ _ lo
  intro k hk
  rw [installed]
  split
  · have e := h.2 (-1-k).toNat
    rw [show (-1:Int)-↑(-1-k).toNat=k by omega,pass,if_pos (by omega)] at e
    rw [e,material,if_pos (by omega)]
  rfl

theorem Ready.chain (h : Ready c (pass v w) x)
    {t : Nat} (le : t≤820) (d : Nat) :
    frame x t (-941-d)=spool w (d+2) t := by
  induction t generalizing d with
  | zero =>
    rw [origin,show (-941:Int)-d= -1-↑(940+d:Nat) by omega,h.2,pass,
      if_neg (by omega),show 940+d-940=d by omega]
  | succ t ih =>
    have prev (j : Nat) : frame x t (-939-j)=spool w j t := by
      by_cases lt : j<2
      · rw [h.copy _ _ (by omega),(install h.1 v).side _ (by omega) j lt]
        rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> rw [supply,spool]
      have e := ih (by omega) (j-2)
      rw [show (-941:Int)-↑(j-2:Nat)= -939-j by omega,Nat.sub_add_cancel (by omega)] at e
      exact e
    rw [add,tick,ih (by omega),show (-941:Int)-d+1= -939-↑(d+1:Nat) by omega,
      show (-941:Int)-d+2= -939-d by omega,prev,prev]
    conv => rhs;rw [spool,Dispatch.makeColumn.step _ _ _ _ (by omega)]
    rw [spool]

theorem Ready.grow (h : Ready c (pass v w) x) :
    Ready (update v c) w (advance x) := by
  refine ⟨(install h.1 v).next.1.copy ?_,fun d => ?_⟩
  · intro j lo
    rw [advance,advance,shift,shift,h.copy _ _ (by omega)]
  rw [advance,shift,show (-1:Int)-d+ -940= -941-d by omega,
      h.chain (by decide),spool,Dispatch.makeColumn.end_at]

theorem pass.read (h : Ready c (pass v w) x) : x (-1)=(!v) := by
  have e := h.2.head
  rw [pass,if_pos (by decide),card] at e
  cases v <;> exact e

end Rule30.Rotor.Front.Pair.Compass.Port
