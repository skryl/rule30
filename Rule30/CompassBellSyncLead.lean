import Rule30.CompassBellSyncPhase

/-!
Pass over the current tape without performing its writes. The same
local reader works at installation and after any translated pop.
Its end is a fixed number of records from the next timing interval.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Sync
open Plan (Target)
open Pulse (Word)
open HeadPilot (q live)
open Duet (slot Slot)
open Ring.Peak (gap)

variable {p : Target} {z j r k s : Nat} {w : Word}

private theorem related (o : Offset z k r) (a : 0<s) (n : Nat)
    (b : Queue.Half.clock s n≤Heads.edge z k) :
    Queue.Half.clock (r+s) n=r+Queue.Half.clock s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Queue.Half.clock,Queue.Half.tick] at b
    have pos : 0<Queue.Half.clock s n := by rw [←Queue.Half.elapsed];omega
    rw [Queue.Half.clock,ih (by omega),Queue.Half.tick,gapShift o pos (by omega),
      Queue.Half.clock,Queue.Half.tick,Nat.add_assoc]

theorem prepared (p : Target) (o : Offset z j r) (t : Nat) :
    roll (live (r+age p z j [])) (Duet.extra z) t ↔ age p z j []+t=Heads.edge z j := by
  have f : Queue.Half.clock (age p z j []) (Duet.extra z)=Heads.edge z j := by
    rw [age,launch,body,←Nat.mul_succ]
    exact Duet.arrive ..
  have a := agePos p z j []
  rw [elapsed (Nat.add_pos_right _ a),related o a _ (Nat.le_of_eq f),f,Nat.add_assoc,
    Nat.add_left_cancel_iff]

inductive Lead (z v : Nat) : Slot p → Row → Nat → Slot p → Prop
  | done {a x t} : vacant v a.odd x=true → roll x (Duet.extra z) t → Lead z v a x t a
  | more {a x t u e} : vacant v a.odd x=false → Read x 0 t →
      Lead z v a.next (q.after x t) u e → Lead z v a x (t+u) e

theorem surviving (p : Target) (z j r : Nat) (b : Bool) (w : Word) :
    q.after (live (r+age p z j (b::w))) (Duet.travel p j b w)=
      live (r+age p z (j+1) w) := by
  rw [Ring.advance,Nat.add_assoc,agePop]

theorem lead (p : Target) (z j : Nat) (w : Word) (o : Offset z (j+w.length) r)
    (t : Nat) (e : Slot p) :
    Lead z (r%13) (slot p j) (live (r+age p z j w)) t e ↔
      age p z j w+t=Heads.edge z (j+w.length) ∧ e=slot p (j+w.length) := by
  induction w generalizing j t with
  | nil =>
    rw [List.length_nil,Nat.add_zero]
    constructor
    · intro g
      cases g with
      | done _ y => exact ⟨(prepared p o _).mp y,rfl⟩
      | more f _ _ => simp [slot,vacancy] at f
    rintro ⟨v,rfl⟩
    exact .done (vacancy ..) ((prepared p o _).mpr v)
  | cons b w ih =>
    have start := o
    rw [endPop] at o ⊢
    have v := agePop p z j b w
    constructor
    · intro g
      cases g with
      | done f _ => simp [slot,vacancy] at f
      | more _ f c =>
        obtain rfl := (digit b start _).mp f
        rw [Duet.nextSlot,surviving] at c
        obtain ⟨m,n⟩ := (ih _ o _).mp c
        exact ⟨by omega,n⟩
    rintro ⟨m,n⟩
    have bound := ageEnd p z (j+1) w
    have e : t=Duet.travel p j b w+(t-Duet.travel p j b w) := by omega
    rw [e]
    refine .more (vacancy ..) ((digit b start _).mpr rfl) ?_
    rw [Duet.nextSlot,surviving]
    exact (ih _ o _).mpr ⟨by omega,n⟩

private theorem scaled (h n : Nat) {s : Nat} (a : 0<s) :
    Queue.Half.clock (2^h*s) n=2^h*Queue.Half.clock s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let m := Queue.Half.clock s n
    have b : 0<m := by unfold m;rw [←Queue.Half.elapsed];omega
    obtain ⟨k,f⟩ := Ring.Peak.factor b
    have g : gap (2^h*m)=2^h*gap m := by
      have i : Ring.Peak.level (2^h*m)=h+Ring.Peak.level m := by
        apply Gray.selected (m:=k)
        rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) b),Nat.pow_add,Nat.mul_assoc]
        exact congrArg (2^h*·) f
      rw [gap,i,Nat.pow_add];rfl
    rw [Queue.Half.clock,ih,Queue.Half.tick,g,←Nat.mul_add]
    rfl

theorem span (z k c n t : Nat) (a : 0<c) :
    roll (live (Heads.edge z k*c)) n t ↔
      Heads.edge z k*c+t=Heads.edge z k*Queue.Half.clock c n := by
  rw [elapsed (Nat.mul_pos (Heads.nonzero z k) a),
    show Heads.edge z k=2^(6*k+Duet.height z) from (Nat.pow_add ..).symm,scaled _ _ a]

private theorem doubling (i n : Nat) :
    Queue.Half.clock (2^i) n=2^(i+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Queue.Half.clock,ih,Queue.Half.tick,Ring.Peak.Color.dyadic,
      ←Nat.mul_two,←Nat.pow_succ];rfl

private theorem shifted (n : Nat) (b : n≤6) : Queue.Half.clock 65 n=64+2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have t : Ring.Peak.level (64+2^n)=n := by
      apply Gray.selected (m:=2^(5-n))
      rw [Nat.sub_add_cancel (Nat.le_trans (by decide : 1≤64) (Nat.le_add_right ..)),Nat.mul_succ,Nat.mul_comm 2 (2^(5-n)),←Nat.pow_succ,
        ←Nat.pow_add,show n+(5-n+1)=6 by omega]
    rw [Queue.Half.clock,ih (by omega),Queue.Half.tick,gap,t,Nat.add_assoc,
      ←Nat.mul_two,←Nat.pow_succ]

/-- The fixed record counts used before and after a write. -/
theorem milestones :
    Queue.Half.clock 1 5=32 ∧ Queue.Half.clock 32 1=64 ∧
    Queue.Half.clock 65 6=128 ∧ Queue.Half.clock 128 1=256 ∧
    Queue.Half.clock 256 4=4096 := by
  exact ⟨doubling 0 5,doubling 5 1,shifted 6 (by decide),doubling 7 1,doubling 8 4⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Sync
