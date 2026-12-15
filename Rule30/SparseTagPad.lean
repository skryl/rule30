import Rule30.SparseTagSpace
import Rule30.Plan.Pinned

/-!
A calibrated population test with width determined before any
comparison. Copy each table twice and pad the rest with neutral
pairs. The report still means a strict minority of high packets.
-/
namespace Rule30.SparseTag.Preview

open HiddenTile.Balance (board detector arrival time firstAt)

def neutral (k : Nat) := List.replicate k false++List.replicate k true

theorem fill (k : Nat) :
    (neutral k).length=2*k ∧ (neutral k).count true=k := by
  have h : (List.replicate k false).count true=0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ];simp [ih]
  simp [neutral,h]
  omega

def packets (w : Bits) :=
  data w++data w++neutral (capacity w-(data w).length)

theorem size (w : Bits) : (packets w).length=2*capacity w := by
  have := room w
  rw [packets,List.length_append,List.length_append,(fill _).1]
  omega

theorem test (w : Bits) : Reaches (CTS.initial program w) ↔
    (packets w).count true<capacity w := by
  have := room w
  rw [answer,packets,List.count_append,List.count_append,(fill _).2]
  omega

def carrier (w : Bits) := board (capacity w) (packets w)
def lock (w : Bits) := time (capacity w) (packets w).length
def fence (w : Bits) := 20000*capacity w

theorem lockAt (w : Bits) : lock w=68+15606*capacity w := by
  rw [lock,time,size];omega

theorem carrierFirst (w : Bits) (t : Nat) :
    firstAt (carrier w) t ↔ Reaches (CTS.initial program w) ∧ t=arrival (packets w) := by
  rw [carrier,←HiddenTile.Balance.encoded,HiddenTile.Balance.reading,test]

def Intact (w : Bits) (x : Row) := ∀ i : Int, i≤↑(fence w) → x i=carrier w i

variable {w : Bits} {x : Row}

theorem Intact.agree (h : Intact w x) (t : Nat) (i : Int) (l : i+↑t≤↑(fence w)) :
    run x t i=run (carrier w) t i := by
  induction t generalizing i with
  | zero => exact h _ (by omega)
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem Intact.match (h : Intact w x) {t : Nat} (l : t≤fence w) :
    detector.fires (run x t) ↔ detector.fires (run (carrier w) t) := by
  have read (j : Fin detector.pattern.length) :
      run x t (detector.start+j.val)=run (carrier w) t (detector.start+j.val) := by
    have m : j.val<13 := by simpa [detector] using j.isLt
    exact h.agree _ _ (by change (-12:Int)+↑j.val+↑t≤_;omega)
  simp only [Detector.fires,read]

theorem Intact.pin (h : Intact w x) (s : ¬Reaches (CTS.initial program w)) :
    Plan.Pinned.Held (run x (lock w)) (-7) := by
  apply Plan.Pinned.pin_of_alternating
  have u : capacity w≤(packets w).count true :=
    Nat.le_of_not_gt fun r => s ((test _).mpr r)
  have a : lock w≤fence w := by
    have := room w
    rw [lockAt,fence];omega
  have e (i : Int) (m : i≤ -7) : run x (lock w) i=decide (i%2=1) := by
    rw [h.agree _ _ (by omega)]
    exact HiddenTile.Balance.stripe u 0 i m
  constructor
  · rw [e _ (by decide)];decide
  intro j l
  rw [e _ (by omega),e _ l]
  by_cases b : j%2=1
  · rw [decide_eq_true b,decide_eq_false (show (j-1)%2≠1 by omega)];rfl
  rw [decide_eq_false b,decide_eq_true (show (j-1)%2=1 by omega)];rfl

theorem Intact.quiet (h : Intact w x) (s : ¬Reaches (CTS.initial program w))
    (t : Nat) : ¬detector.fires (run x t) := by
  have := room w
  by_cases a : t≤fence w
  · rw [h.match a]
    exact HiddenTile.Balance.silent (Nat.le_of_not_gt fun e => s ((test _).mpr e)) t
  have p := h.pin s (t-lock w)
  have m : lock w≤t := by rw [lockAt];unfold fence at a;omega
  rw [←run_add,Nat.add_sub_of_le m] at p
  intro q
  have z : run x t (-7)=false := q ⟨5,by simp [detector]⟩
  rw [p] at z
  contradiction

theorem date {w : Bits} (s : Reaches (CTS.initial program w)) :
    512*capacity w<arrival (packets w) ∧ arrival (packets w)≤fence w := by
  have := (test _).mp s
  rw [arrival,size,fence]
  omega

theorem Intact.first (h : Intact w x) (s : Reaches (CTS.initial program w)) :
    firstAt x (arrival (packets w)) := by
  have a := (carrierFirst w _).mpr ⟨s,rfl⟩
  have l := (date s).2
  refine ⟨(h.match l).mpr a.1,?_⟩
  intro t f
  by_cases g : t≤fence w
  · exact a.2 _ ((h.match g).mp f)
  omega

theorem Intact.exact (h : Intact w x) :
    Reaches (CTS.initial program w) ↔ detector.eventually x := by
  constructor
  · exact fun a => ⟨_,(h.first a).1⟩
  rintro ⟨t,b⟩
  exact Classical.byContradiction fun s => h.quiet s t b

end Rule30.SparseTag.Preview
