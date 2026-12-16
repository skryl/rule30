import Rule30.ForwardLoomHarvestVisit

namespace Rule30.ForwardLoom.Harvest
open Seam Cycle

def clockIndex (n i : Nat) := if n<i then 27*n+13 else 27*i+11
def Result (X : Row) (n : Nat) : Option Nat → Prop
  | some i => Strike X (clockIndex n i)
  | none => Cycle.Safe X

theorem indexNext (n i : Nat) : clockIndex (n+1) (i+1)=27+clockIndex n i := by
  rw [clockIndex,clockIndex]
  split <;> split <;> omega

theorem extend {X Y : Row} {n : Nat} {z : Option Nat}
    (g : Route X 27 Y) (h : Result Y n z) :
    Result X (n+1) (z.map Nat.succ) := by
  cases z with
  | none => exact g.safe h
  | some i =>
    change Strike X (clockIndex (n+1) (i+1))
    rw [indexNext]
    exact g.strike h

theorem response {q : Bool} {w : Word} {x : Nat} (h : low (home (q ^^ orientation w)) x) :
    Result (Harvest.scan w x) w.length (Harvest.report q w) := by
  induction w generalizing q x with
  | nil =>
    cases q
    · exact (unmarked h).1.intact
    exact (Harvest.marked h).2.2
  | cons c w ih =>
    rw [Harvest.report,List.cons_append,first,List.length_cons]
    split
    · rename_i e
      cases q <;> cases c <;> try contradiction
      rw [Result,clockIndex,if_neg (by omega),Harvest.expose]
      rw [parity] at h
      exact loud h _
    rename_i e
    obtain ⟨y,m,t⟩ := advance h (Bool.eq_false_iff.mpr e)
    exact Harvest.extend t (ih m)

theorem loud {w : Word} {i : Nat} (h : Harvest.report true w=some i) :
    Strike (Harvest.input w) (54+clockIndex w.length i) := by
  obtain ⟨x,g,t,_⟩ := loaded w
  have a := Harvest.response g
  rw [h,Result] at a
  exact t.strike a

theorem quiet {w : Word} (h : Harvest.report true w=none) :
    Cycle.Safe (Harvest.input w) := by
  obtain ⟨x,g,t,_⟩ := loaded w
  have a := Harvest.response g
  rw [h,Result] at a
  exact t.safe a

end Rule30.ForwardLoom.Harvest
