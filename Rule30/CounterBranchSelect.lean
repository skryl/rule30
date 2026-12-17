import Rule30.CounterBranchInput
import Rule30.PeriodicChannel

/-!
The generated conjunction alone selects an address. At the time
of the write, even replacement of the entire suffix to its east
cannot affect this choice.
-/
namespace Rule30.CounterBranch
open Carrier (ray Agree)
open Transit.Wake

variable {x : Row} {c a b : Bool} {t : Nat}

theorem select (eq : Agree 64 (ray x t) (row (route c))) :
    Slot x 3 8 ∧ Slot x 6 (addr c) := by
  obtain ⟨s,r⟩ := (branch c).slot (y:=ray x t) (fun k l => (eq k l).symm)
  exact ⟨⟨t,reproduce (low c) (fun k l => (eq _ (by omega)).symm)⟩,
    t+s,by rw [Carrier.add];exact r⟩

theorem steer (h : Agree 63 (ray x t) (ray (input a b) 2))
    (v : ray x t 64=c) : Agree 64 (ray x (t+4)) (row (route c)) := by
  have e : Agree 64 (ray x t) (ray (input c c) 2) := by
    intro k l
    by_cases g : k≤63
    · exact (h _ g).trans (through a b c k g)
    rw [show k=64 by omega,v,gate,Bool.and_self]
  intro j u
  have q := e.after 4 j u
  rw [←Carrier.add,←Carrier.add] at q
  exact q.trans (latch c _ u)

theorem result (a b : Bool) :
    Slot (input a b) 3 8 ∧ Slot (input a b) 6 (addr (a && b)) :=
  select (steer (a:=a) (b:=b) (fun _ _ => rfl) (gate a b))

theorem changed (a b : Bool) :
    let y := Channel.flipAt (ray (input a b) 2) 64
    Slot y 3 8 ∧ Slot y 6 (addr (!(a && b))) := by
  intro y
  apply select (t:=0+4)
  apply steer (a:=a) (b:=b) (t:=0)
  · intro i l
    simp [start,y,Channel.flipAt,show i≠64 by omega]
  simp [start,y,Channel.flipAt,gate]

theorem unbounded (a b : Bool) (n : Nat) :
    ∃ j, (addr (a && b):Int)+n≤j ∧ Slot (input a b) (6*2^n) j :=
  (result a b).2.unbounded (by decide) _

end Rule30.CounterBranch
