import Rule30.CouplerStripeRiseSeekResult

/-! A stand-alone comparison needs neither earlier verdicts
nor a time cutoff. The adjacent match itself implies that
the first trip ended before the second launch. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay.Seek
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
open Pair.Script (skip jump Small Turn Seen)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Match (x : Row) (m : Nat) :=
  ∃k a,Pair.Mark x (start m) k a ∧ one x (tick (finish m)) k a=.eq

def Read (x : Row) (m : Nat) := Match (row x (phase x)) m

variable {x : Row} {m : Nat}

theorem safe (p : Pivot.Enabled x) (m : Nat) : Match x m ↔ Signal x m := by
  constructor
  · rintro ⟨k,a,h,y⟩
    have l := pos m
    obtain ⟨u,v⟩ := h.valid p l.1
    obtain ⟨j,b⟩ := visit p (show 0<finish m by omega)
    have d := (Pair.correct p (k:=k-a.toNat) (by omega)
      (by cases a <;> simp <;> omega) b (!a)).2.1.mp y
    rw [near u] at d
    obtain ⟨r,q⟩ := rank m
    have c := (Stop.compare (v:=9) p v b rfl q).1.mp (by omega)
    exact (check p q v).2.mpr (by omega)
  rintro ⟨k,a,h,_,y⟩
  exact ⟨k,a,h,y⟩

theorem single (p : Pivot.Enabled x) (m : Nat) : Match x m ↔ Fire x m := by
  rw [safe p m]
  refine ⟨fun s => ?_,And.right⟩
  obtain ⟨r,q⟩ := rank m
  by_cases y : Aligned x 0 1
  · rw [Aligned,show frame x 0=x by simp [frame,tick]] at y
    subst x
    have v := (Pair.Script.uncut 1 m).see (pos m).1 (Nat.le_refl m) ⟨20,(dates m).1⟩ q
    exact False.elim (exclusive p m ⟨(check p q v).1.mpr rfl,s⟩)
  obtain ⟨i,d⟩ := mismatch p 0 1 y
  obtain ⟨e,a⟩ := (cut p d q).2.mp s
  exact (test p d m).mpr ⟨by rwa [e],a⟩

theorem aloneRead {i : Int} {e : Nat} {u z : Bool}
    (p : Pins x i e u z) (h : Setup m i e) (g : Pivot.Edge x) (n : Nat) :
    Read x n ↔ Report x n := by
  rw [Read,Report,align p h,single (ready p h g)]

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay.Seek
