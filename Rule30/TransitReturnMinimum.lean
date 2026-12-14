import Rule30.TransitReturn64
import Rule30.TransitReturnCover

/-!
Sixty-four ticks suffice for every flat four-site table. Some such
table cannot be supplied sooner by any finite returning exterior,
even allowing a different exterior and duration for every table.
-/
namespace Rule30.Controlled.Exact.Lift.Library
open Arithmetic
open Transit (X steps path)
open Transit.ReturnTrace.Catalog (count cover Traces)

theorem slow_key :
    ∃ k : Key, ∀ y : X, ∀ t, steps y t = y →
      Same 4 (scan (path y t)) (operation k) → 64≤t := by
  classical
  by_cases h : ∀ k : Key, ∃ i, i<count ∧
      ∃ p x, Traces i p x ∧ Same 4 (scan (path x p)) (operation k)
  · let key (i : Nat) : Key := ⟨i%4096,Nat.mod_lt _ (by decide)⟩
    let index (i : Nat) := Classical.choose (h (key i))
    have value (i : Nat) : index i<count ∧
        ∃ p x, Traces (index i) p x ∧ Same 4 (scan (path x p)) (operation (key i)) :=
      Classical.choose_spec (h (key i))
    obtain ⟨a,b,lt,le,e⟩ := Cascade.duplicate count index (fun i => (value i).1)
    obtain ⟨p,x,f,u⟩ := (value a).2
    obtain ⟨q,y,g,v⟩ := (value b).2
    rw [e] at f
    rw [Transit.ReturnTrace.Catalog.same f g] at u
    have z := congrArg Fin.val ((unique _ _).mp (u.symm.trans v))
    change a%4096=b%4096 at z
    unfold count at le
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at z
    omega
  rw [Classical.not_forall] at h
  obtain ⟨k,bad⟩ := h
  refine ⟨k,fun y t r s => Nat.le_of_not_gt (fun lt => ?_)⟩
  obtain ⟨i,e,w⟩ := cover lt r
  exact bad ⟨i,e,t,y,w,s⟩

def Performs (k : Key) (y : X) (t : Nat) :=
  steps y t = y ∧ ∀ x (i : Nat), i<4 →
    run (Transit.seed 4 y x) t (↑t-(i:Int)) = operation k x i

theorem optimal :
    (∀ k, Performs k (program k) 64) ∧
    ∃ k, ∀ y t, Performs k y t → 64≤t := by
  constructor
  · intro k
    exact ⟨returns k,fun x i lt =>
      (Transit.register _ _ _ _ _ lt).trans (correct k x i lt)⟩
  obtain ⟨k,u⟩ := slow_key
  exact ⟨k,fun y t e => u y t e.1 (fun x i lt =>
    (Transit.register _ _ _ _ _ lt).symm.trans (e.2 x i lt))⟩

end Rule30.Controlled.Exact.Lift.Library
