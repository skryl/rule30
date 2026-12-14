import Rule30.QuickTwentyClock

/-!
Two finite stationary patterns. The first announces the mandatory
NAND and the second announces an enabled conditional NAND.
-/
namespace Rule30.Quick.Twenty
open Decade (packed)
open Pace (Active)

def tag (main : Bool) := if main then 1 else 9
def token (main : Bool) : Detector :=
  ⟨-14, List.ofFn (fun j : Fin 16 =>
    if j.val=15 then false else ground (tag main) (14-j.val)), by simp⟩

def Report (u : Row) := (token true).fires u ∨ (token false).fires u

theorem match_token {u : Row} {b : Bool} : (token b).fires u ↔
    (∀ i : Fin 15, u (-↑i.val)=ground (tag b) i.val) ∧ u 1=false := by
  unfold Detector.fires token
  simp only [List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  change (∀ j : Fin 16, u (-14+↑j.val)=
    if j.val=15 then false else ground (tag b) (14-j.val)) ↔ _
  constructor
  · intro h
    refine ⟨?_,h 15⟩
    intro i
    have a := h ⟨14-i.val,by omega⟩
    dsimp only at a
    rw [if_neg (by omega),show (-14:Int)+↑(14-i.val)= -↑i.val by omega,
      show 14-(14-i.val)=i.val by omega] at a
    exact a
  rintro ⟨l,r⟩ j
  split
  · next e => rw [e];exact r
  rw [show (-14:Int)+↑j.val= -↑(14-j.val) by omega]
  exact l ⟨_,by omega⟩

private theorem distinguish (b : Bool) (d : Nat) (e : d<20) :
    (∀ i : Fin 15, ground d i.val=ground (tag b) i.val) ↔ d=tag b :=
  (show ∀ c : Bool, ∀ j : Fin 20,
    (∀ i : Fin 15, ground j.val i.val=ground (tag c) i.val) ↔ j.val=tag c
    by decide +kernel) b ⟨d,e⟩

private theorem reading (b : Bool) (d x : Nat) (e : d<20) :
    (token b).fires (packed (ground d) x) ↔ d=tag b ∧ x.testBit 0=false := by
  rw [match_token]
  have a := distinguish b d e
  simp only [Decade.west,a]
  rfl

variable {x : Nat}

private theorem contact (a : Ready x) : (sweep x 1).testBit 0=(!enable x) := by
  rw [sweep,Watched.tick_zero,sweep,a.1]
  simp [enable,localRule,Quick.clock]

theorem test (h : Active x) (t : Nat) (b : Bool) :
    (token b).fires (run (row x) t) ↔ t%20=tag b ∧
      (b=true ∨ Pace.result (round x (t/20))=true) := by
  rw [phase h.1,reading _ _ _ (by omega)]
  have k := active h (t/20)
  apply and_congr_right
  intro u
  cases b
  · rw [u]
    change (sweep (Quick.next _) 1).testBit 0=false ↔ _
    rw [contact k.1.next,Pace.update k]
    simp
  rw [u]
  change (sweep _ 1).testBit 0=false ↔ _
  rw [contact k.1,k.2]
  simp

theorem main (h : Active x) (t : Nat) :
    (token true).fires (run (row x) t) ↔ t%20=1 := by simp [test h,tag]

theorem extra (h : Active x) (t : Nat) :
    (token false).fires (run (row x) t) ↔ t%20=9 ∧ Pace.result (round x (t/20))=true := by
  simp [test h,tag]

theorem exact (h : Active x) (t : Nat) :
    Report (run (row x) t) ↔ t%20=1 ∨ (t%20=9 ∧ Pace.result (round x (t/20))=true) := by
  rw [Report,main h,extra h]

end Rule30.Quick.Twenty
