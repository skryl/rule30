import Rule30.DoubleTapePentRadixShiftEdit

/-! A single four-appendant installation. Both generated digits
make independent contributions to the later alarm. The raw next
literals remain fixed at 01 in all four experiments. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift

theorem Schedule.asleep (p : Schedule) (n : Nat) : (p.operations n).next 4=4 := by
  rw [Schedule.operations]
  split
  · change store false false _ _=4
    simp only [store,left,middle,right,Bool.false_and,Bool.false_or]
    rfl
  rfl

theorem later.succ (p : Schedule) (b c : Bool) (r : Nat) :
    later p b c (r+1)=(p.operations (1+r)).next (later p b c r) := rfl

namespace Four
open Pair (bits)
open Seven (Seen)

def plan : Schedule := ⟨fun m => (decide (m%2=0),true)⟩

theorem repeats : plan.Repeats 2 := by
  refine ⟨by decide,fun m => ?_⟩
  simp only [plan,Nat.add_mod_right]

theorem program (j : Fin 4) :
    (plan.source 2 repeats.1).rules j=[[true,true],[],[false,true],[]][j.val]! :=
  by decide +revert +kernel

def due (b c : Bool) (n : Nat) : Prop :=
  if b then c=true ∧ 6≤n else if c then 4≤n else 2≤n

instance (b c : Bool) (n : Nat) : Decidable (due b c n) := by unfold due;infer_instance

set_option maxRecDepth 7000
set_option maxHeartbeats 20000000

theorem early (b c : Bool) (r : Fin 6) : later plan b c r.val=4 ↔ due b c (1+r.val) :=
  by decide +revert +kernel

theorem loop (r : Nat) : later plan true false (r+5)=later plan true false (r+1) := by
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    have e := (plan.periodic repeats).2 (1+(r+1)) (by omega)
    rw [show r+1+5=r+5+1 by omega,later.succ,ih,later.succ]
    rw [show 1+(r+5)=1+(r+1)+2*2 by omega,e]
    rfl

theorem quiet (r : Nat) : later plan true false r≠4 := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases l : r<6
    · intro e
      exact (by decide : false≠true) ((early true false ⟨r,l⟩).mp e).1
    have w := loop (r-5)
    rw [show r-5+5=r by omega] at w
    rw [w]
    exact ih _ (by omega)

theorem answer (b c : Bool) (r : Nat) : later plan b c r=4 ↔ due b c (1+r) := by
  induction r with
  | zero => exact early b c 0
  | succ r ih =>
    by_cases l : r+1<6
    · exact early b c ⟨r+1,l⟩
    have e : due b c (1+r) ∨ (b=true ∧ c=false) := by
      cases b <;> cases c <;> simp [due] <;> omega
    rcases e with h|⟨rfl,rfl⟩
    · rw [later.succ,ih.mpr h,plan.asleep]
      cases b <;> cases c <;> simp [due] at h ⊢ <;> omega
    exact iff_of_false (quiet _) (by simp [due])

variable {x : Row}

theorem exactReport (s : Installed x plan full) (b c : Bool) (t : Nat) :
    (Seen (edit x b c) t ↔ ∃n,t=anchor n ∧ due b c n) ∧
    (detector.fires (edit x b c t) ↔ ∃n,t=anchor n ∧ due b c n) := by
  have q : (∃r,t=anchor (1+r) ∧ later plan b c r=4) ↔ ∃n,t=anchor n ∧ due b c n := by
    constructor
    · rintro ⟨r,e,u⟩
      exact ⟨_,e,(answer _ _ _).mp u⟩
    rintro ⟨n,e,u⟩
    have l : 1≤n := by unfold due at u;split at u <;> first | omega | split at u <;> omega
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
    exact ⟨r,e,(answer _ _ _).mpr u⟩
  exact ⟨(s.edits b c t).1.trans q,(s.edits b c t).2.trans q⟩

theorem next (s : Installed x plan full) (b c : Bool) :
    let z := run (resumed x b c) period
    run (putB x b) 2041 518=true ∧
    run z 60242 4289=b ∧ run z 61269 3815=c ∧
    run z 63323 2863=false ∧ run z 65364 1921=true ∧
    run z 64348 2402=c ∧ run z 66389 1460=(b && !c) ∧ run z 68430 518=(b && c) := by
  have w := s.intervene 0 (by rfl) b c
  have r := w.2
  refine ⟨w.1,r.head.bit,r.flag.bit,r.next.1,r.next.2.1,?_⟩
  have t := r.next.2.2
  change run (run (resumed x b c) period) 64348 2402=(c || (b && false)) ∧
    run (run (resumed x b c) period) 66389 1460=(b && if c then false else true) ∧
    run (run (resumed x b c) period) 68430 518=(b && c && true) at t
  cases c <;> simpa using t

end Four
end Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
