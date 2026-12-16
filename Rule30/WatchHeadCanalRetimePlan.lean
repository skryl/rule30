import Rule30.WatchHeadCanalRetimeSilent

/-! Each unary map can be selected independently in advance.
All four sender inputs now share the same contact schedule.
Additional controls after the last station are excluded. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime
open Meter.Thirteen.Link (bearing distance)
open Meter.Thirteen.Split
namespace Silent

def select (f : Bool → Bool) : Gate :=
  match f false,f true with
  | false,false => .clear
  | false,true => .wire
  | true,false => .mirror
  | true,true => .late

theorem choice (f : Bool → Bool) : preserves (select f)=true ∧ ∀a,out (select f) a=f a := by
  unfold select
  cases h : f false <;> cases q : f true <;> refine ⟨rfl,?_⟩ <;> intro a <;>
    cases a <;> simp [out,h,q]

def plan (n : Nat) (F : Nat → Bool → Bool) (j : Nat) :=
  if j≤distance n then select (F j) else .wire

def apply (F : Nat → Bool → Bool) (a : Bool) : Nat → Bool
  | 0 => a
  | j+1 => F j (apply F a j)

variable {x : Row} {a : Bool} {n : Nat} {p : Meter.Thirteen.Two.Data}
  {G : Nat → Gate}

theorem safe (n : Nat) (F : Nat → Bool → Bool) : Preserving (plan n F) := by
  intro j
  rw [plan]
  split
  · exact (choice _).1
  rfl

theorem bounded (n : Nat) (F : Nat → Bool → Bool) : finite (plan n F) n := by
  intro j l
  rw [plan,if_neg (by omega)]

theorem agrees (n : Nat) (F : Nat → Bool → Bool) (a : Bool) (j : Nat)
    (l : j≤distance n+1) : bits (plan n F) a j=apply F a j := by
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [bits,apply,ih (by omega),plan,if_pos (by omega),(choice _).2]

theorem result (h : Line.Start x n p) (F : Nat → Bool → Bool) :
    let y := road x n (plan n F)
    let u := apply F p.1 (distance n+1)
    ((∃i,Meter.Thirteen.Cycle.alarm y i) ↔ halt p) ∧
    (halt p → Pulse (y (endTime n u)) 0 ∧
      (∀i<endTime n u,¬hit (y i) 0) ∧ Meter.Thirteen.Cycle.Miss y (Line.arrival n u)) ∧
    (¬halt p → y=run x ∧ Meter.Thirteen.Link.Quiet y) := by
  dsimp only
  rw [Meter.Thirteen.Split.outcome]
  rcases p with ⟨a,b⟩
  cases b
  · rw [identical h (safe n F)]
    exact ⟨iff_of_false (fun ⟨i,v⟩ => h.negative.2.2 i v) Bool.false_ne_true,
      fun f => False.elim (Bool.false_ne_true f),fun _ => ⟨rfl,h.negative⟩⟩
  have r := Retime.result h (bounded n F)
  dsimp only [exitBit] at r
  rw [agrees _ _ _ _ (Nat.le_refl _)] at r
  exact ⟨iff_of_true ⟨_,r.2.2.2.2.2.1⟩ rfl,fun _ => r,fun f => False.elim (f rfl)⟩

end Silent
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime
