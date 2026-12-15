import Rule30.TwoSixValveBranch

/-!
The gate-equipped installation has a uniform strip observer for the
halting problem, with repeated opportunities to see every successful
branch. Any fixed strip, even observed for all time, is insufficient
for the same family of installations.
-/
namespace Rule30.Two.Six.Valve
open Ray (Table)
open Rail (Window window encoder grab)
open Rail.Early (precision destination)
open Pilot.Limit (table yes no HaltsHere common)

variable {m : Nat} (p : Table m) (c : Ray.State m)

theorem stops (h : Halts (Two.step p) (Two.stopped p) c) :
    ∃ n, p (destination p c n)=.halt := by
  obtain ⟨n,e⟩ := (Finite.equivalent p c).mp h
  refine ⟨n,?_⟩
  unfold Finite.stopped at e
  rw [destination,Log.next_step,Finite.step,e]
  exact e

theorem single_window :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ t v, Window (run (encoder.row (padded (Log.input p c))) t) v ∧ observe v=true := by
  constructor
  · intro a
    obtain ⟨n,e⟩ := stops p c a
    have h := window (padded (Log.input p c)) (tick p c n 0) (margin p c n)
    exact ⟨_,_,h,accepted p c n e 0 h (by rw [grab,List.length_ofFn];omega)⟩
  rintro ⟨t,v,h,g⟩
  exact sound p c t h g

theorem recurring :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ a b j, ∀ d v, Window (run (encoder.row (padded (Log.input p c))) (a+2^j*d)) v →
        b≤v.length → observe v=true := by
  constructor
  · intro a
    obtain ⟨n,e⟩ := stops p c a
    exact ⟨date p c n+announce (here p c n) m,margin p c n,precision p c n,
      fun d _ h l => accepted p c n e d h l⟩
  rintro ⟨a,b,j,h⟩
  have g := window (padded (Log.input p c)) (a+2^j*0) b
  exact sound p c _ g (h _ _ g (by rw [grab,List.length_ofFn];omega))

def strip (n : Nat) (c : Ray.State 3) (t : Nat) (j : Fin n) :=
  run (encoder.row (padded (Log.input table c))) t (14+↑t-↑j.val)

theorem indistinguishable (k : Nat) :
    strip (15+common k) (yes k)=strip (15+common k) (no k) := by
  funext t j
  have a : 5+common k≤(padded (Log.input table (yes k))).length := by
    rw [padded,List.length_append,pad,List.length_replicate]
    exact Nat.add_le_add_left (Pilot.Limit.enough k) _
  have b : 5+common k≤(padded (Log.input table (no k))).length := by
    rw [padded,List.length_append,pad,List.length_replicate,←Pilot.Limit.width_eq]
    exact Nat.add_le_add_left (Pilot.Limit.enough k) _
  apply Rail.agree a b _ t _ (by omega)
  intro i l
  unfold padded
  by_cases g : i<pad.length
  · rw [List.getElem_append_left g,List.getElem_append_left g]
  rw [List.getElem_append_right (by omega),List.getElem_append_right (by omega)]
  exact Pilot.Limit.same_bit (by simp only [pad,List.length_replicate] at g ⊢;omega)

theorem unbounded (n : Nat) (D : (Nat → Fin n → Bool) → Prop) :
    ¬∀ c, HaltsHere c ↔ D (strip n c) := by
  intro h
  have e : strip n (yes n)=strip n (no n) := by
    funext t j
    have a := indistinguishable n
    have b : j.val<15+common n := by unfold common;omega
    exact congrFun (congrFun a t) ⟨j.val,b⟩
  have u := (h (yes n)).mp (Pilot.Limit.positive _)
  rw [e] at u
  exact Pilot.Limit.negative n ((h (no n)).mpr u)

end Rule30.Two.Six.Valve
