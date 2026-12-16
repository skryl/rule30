import Rule30.CopperGuardHarbor

/-! Surviving one low phase locks the western clock permanently.
A second, exposed side of that same clock provides the detector. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}


theorem Cap.again (h : Cap x a 9) (u : x (a+1)=false) : run x 10 (a+1)=false := by
  have v : Stable x a 9 10 := by
    apply h.stable
    intro i l k
    rw [show i=0 by omega]
    exact u
  have e : ∀z : Fin 32,low.testBit z.val=true → (pull 9 10 low).testBit z.val=true := by
    decide +kernel
  exact (masks _ _).1.mp (transfer v (e ⟨plate x a,short x (a+1) 5⟩ ((masks x a).1.mpr u)))

theorem Cap.forever (h : Cap x a p)
    (u : ∀i<10,(p+i)%10=9 → run x i (a+1)=false) (t : Nat) :
    Stable x a p t := by
  apply h.stable
  suffices m : ∀i,(p+i)%10=9 → run x i (a+1)=false from fun i _ => m i
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro l
    by_cases b : i<10
    · exact u _ b l
    have v : Stable x a p i := h.stable ih
    have q : (p+(i-10))%10=9 := by omega
    have w : Cap (run x (i-10)) a 9 := (v _ (by omega)).phase q
    have e := w.again (ih _ (by omega) q)
    rwa [←run_add,show i-10+10=i by omega] at e

def Boot (x : Row) : Prop := Cap x 0 0 ∧ plate x 0%4=3
def lit : Nat := 0x88888888

private theorem stat : ∀v : Fin 32,
    (lit.testBit v.val=true ↔ v.val%4=3) ∧
    (v.val%4=3 → (pull 0 9 low).testBit v.val=true ∧
      (pull 0 10 lit).testBit v.val=true) := by decide +kernel

theorem Boot.stable (h : Boot x) (t : Nat) : Stable x 0 0 t := by
  apply h.1.forever
  intro i l e
  rw [show i=9 by omega]
  have v : Stable x 0 0 9 := h.1.stable (by intro j r q;omega)
  exact (masks _ _).1.mp (transfer v
    (((stat ⟨plate x 0,short x 1 5⟩).2 h.2).1))

theorem Boot.next (h : Boot x) : Boot (run x 10) :=
  ⟨(h.stable 10 10 (by decide)).phase (by decide),
    (stat ⟨plate (run x 10) 0,short _ 1 5⟩).1.mp
      (transfer (h.stable 10) (((stat ⟨plate x 0,short x 1 5⟩).2 h.2).2))⟩

theorem Boot.every (h : Boot x) (k : Nat) : Boot (run x (10*k)) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Nat.mul_succ,run_add]; exact ih.next

theorem Boot.center (h : Boot x) (t : Nat) : run x t 0=decide (t%10≠9) :=
  (h.stable t t (by omega)).center.trans (by rw [rhythm,Nat.zero_add])

def trace (v : Nat) :=
  if v=19 then 0x155 else if v=3 then 0x15 else
    if v=7 ∨ v=11 ∨ v=27 then 0x55 else 5

def band (v : Nat) :=
  if v=19 then 10 else if v=3 then 6 else
    if v=7 ∨ v=11 ∨ v=27 then 8 else 4

private theorem strip : ∀v : Fin 32,v.val%4=3 → ∀i : Fin 10,
    (pull 0 i.val (if (trace v.val).testBit i.val then high else low)).testBit v.val=true := by
  decide +kernel

theorem Boot.tone (h : Boot x) (l : t<10) :
    run x t 1=(trace (plate x 0)).testBit t := by
  have e := transfer (h.stable t) (strip ⟨plate x 0,short x 1 5⟩ h.2 ⟨t,l⟩)
  dsimp only at e
  cases u : (trace (plate x 0)).testBit t
  · rw [u,if_neg (by decide)] at e
    exact (masks _ _).1.mp e
  rw [u,if_pos rfl] at e
  exact (masks _ _).2.mp e

end Rule30.Copper.GuardHarbor
