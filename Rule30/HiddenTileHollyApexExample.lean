import Rule30.HiddenTileHollyApexScript

/-! The fixed D,I loop is healthy on values one through eleven.
Zero empties at step thirteen, keeps a pending alarm through two
disabled transmissions, then produces a physical flag and a high.
The two disabled transmissions reappear each twenty-six steps. -/
namespace Rule30.TagRelay.Apex.Repeater
open HiddenTile.Ivy.Fifo (line)

def demo : Script :=
  ⟨2,by decide,fun j => if j.val=0 then 0 else 2,
    fun j => decide (j.val≠13 ∧ j.val≠14)⟩

theorem demoLive : permit demo 15=true := by decide

theorem counter (r : Active) (h : 1≤r.val ∧ r.val≤11) (n : Nat) :
    state (play demo) r n=if n%2=0 then r else follow 0 r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state,ih]
    have e : play demo n=if n%2=0 then 0 else 2 := rfl
    by_cases a : n%2=0
    · rw [e,if_pos a,if_pos a,if_neg (by omega)]
    rw [e,if_neg a,if_neg a,if_pos (by omega)]
    exact (by decide +kernel : ∀u : Active,1≤u.val ∧ u.val≤11 → follow 2 (follow 0 u)=u) _ h

theorem healthy (r : Active) (h : 1≤r.val ∧ r.val≤11) (k : Nat) :
    queue (play demo) r k≠[] := by
  rw [queue,counter _ h]
  have a : ∀u : Active,u.val≤11 → ∀o : Op,∀t : Fin 13,content o u t.val≠[] :=
    by decide +kernel
  apply a _ _ _ ⟨k%13,by omega⟩
  split
  · exact h.2
  exact (by decide +kernel : ∀v : Active,1≤v.val ∧ v.val≤11 → (follow 0 v).val≤11) _ h

theorem halts (k : Nat) : queue (play demo) 0 k=[] ↔ 13≤k := by
  by_cases h : 13≤k
  · exact ⟨fun _ => h,fun _ => remains (k:=13) (by decide +kernel) _ h⟩
  rw [queue,show k/13=0 by omega,Nat.mod_eq_of_lt (by omega),state]
  have f : content (play demo 0) 0 k≠[] :=
    (by decide +kernel : ∀u : Fin 13,content (play demo 0) 0 u.val≠[]) ⟨k,by omega⟩
  exact ⟨fun u => False.elim (f u),fun u => False.elim (h u)⟩

variable {x : Row} {r : Active}

theorem quiet (g : Start x (play demo) (permit demo) r) (h : 1≤r.val ∧ r.val≤11)
    (t : Nat) : ¬detected x t := by
  rw [rolling g]
  rintro ⟨k,_,e,_⟩
  exact healthy _ h _ e

theorem suppressed (g : Start x (play demo) (permit demo) 0)
    (k : Nat) (a : k=13 ∨ k=14) :
    raw (run x (length*k+662))=13 ∧ flag (run x (length*k+662))=false ∧
    run x (length*k+2115) sensor=false := by
  have e := (saved (play demo) (permit demo) 0 k).mpr
    ⟨(halts k).mpr (by omega),by rcases a with rfl|rfl <;> decide⟩
  rw [run_add,run_add x,(visit g k).fields.2.2,(visit g k).fields.2.1,(visit g k).bit,e]
  decide

theorem first (g : Start x (play demo) (permit demo) 0) :
    detected x (length*15+2109) ∧ (∀t,t<length*15+2109 → ¬detected x t) ∧
    flag (run x (length*15+662))=true ∧ run x (length*15+2115) sensor=true := by
  have a := And.intro ((halts 15).mpr (by decide)) demoLive
  refine ⟨(rolling g _).mpr ⟨15,rfl,a⟩,?_,(pulses g 15).1.mpr a,(pulses g 15).2.mpr a⟩
  intro t l u
  obtain ⟨k,rfl,h,b⟩ := (rolling g t).mp u
  rw [halts] at h
  have e : k=13 ∨ k=14 := by unfold length at l;omega
  have f : permit demo k=false := by rcases e with rfl|rfl <;> decide
  rw [f] at b
  contradiction

end Rule30.TagRelay.Apex.Repeater
