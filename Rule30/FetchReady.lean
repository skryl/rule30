import Rule30.FetchGate

/-!
All later pairs survive arbitrary substitutions in the current
gate. Without substitutions the output picks exactly one of the
two new values. Setting the two new values independently tests
both branches and all equality cases.
-/
namespace Rule30.Fetch
open Packet Plan.Packed
open Forward (put)

variable {r : Row} {j : Int} {s : Bool} {p : Tape}

private theorem unaffected (r : Row) (j : Int) (q e x y : Bool)
    (i : Int) (lt : i<j-604) : finish r j q e x y i=run r 312 i := by
  rw [finish,show 312=165+147 by decide,run_add]
  apply light_cone
  intro a _ ha
  rw [assign,put,if_neg (by omega),put,if_neg (by omega),bank,
    show 165=163+2 by decide,run_add]
  apply light_cone
  intro b _ hb
  rw [set,put,if_neg (by omega),decision,show 163=138+25 by decide,run_add]
  apply light_cone
  intro c _ hc
  rw [issue,put,if_neg (by omega)]

theorem resume (h : Ready r j s p) (q e x y : Bool) :
    Ready (finish r j q e x y) (j-146) (route s (p 0).2 q e x y)
      (fun i => p (i+1)) := by
  have z := Has.split (n:=458) (m:=4) (a:=code (p 1))
    (b:=state (route s (p 0).2 q e x y)) (output h q e x y)
  constructor
  · rw [show j-146=j-604+↑(458:Nat) by omega]
    exact z.2
  intro k
  cases k with
  | zero =>
    rw [show reader.start (j-146) 0=j-604 by change j-146-458=j-604;omega]
    exact z.1
  | succ k =>
    have a : Ready (run r 312) (j-146) (pick (p 0) s) (fun i => p (i+1)) := by
      rw [show j-146=j+↑reader.ticks-↑reader.width by
        change j-146=j+312-458;omega]
      exact h.next valid
    intro i hi
    rw [a.tape (k+1) i hi,unaffected]
    change i<458 at hi
    change j-146-458*(↑(k+1)+1)+↑i<j-604
    omega

private theorem unchanged (r : Row) (i : Int) : put r i (r i)=r := by
  funext j
  rw [put]
  split
  · subst j;rfl
  rfl

theorem ordinary_decision (h : Ready r j s p) :
    decision r j (command s (p 0).2)=run r 163 := by
  rw [decision,issue,← (overwrite h).2,unchanged,← run_add]

theorem ordinary_set (h : Ready r j s p) :
    set r j (command s (p 0).2) s=run r 163 := by
  have z := (controls h (command s (p 0).2)).2
  rw [ordinary_decision h,(normal s (p 0).1 (p 0).2).1] at z
  rw [set,ordinary_decision h,← z,unchanged]

theorem ordinary_bank (h : Ready r j s p) :
    bank r j (command s (p 0).2) s=run r 165 := by
  rw [bank,ordinary_set h,← run_add]

theorem actual (h : Ready r j s p) :
    run r 165 (j-106)=(p 0).1 ∧ run r 165 (j-73)=(p 0).2 := by
  have z := written h (command s (p 0).2) s
  rwa [ordinary_bank h,(normal s (p 0).1 (p 0).2).2.1] at z

def write (r : Row) (j : Int) (x y : Bool) :=
  put (put (run r 165) (j-106) x) (j-73) y

theorem choose_new (h : Ready r j s p) (x y : Bool) :
    Ready (run (write r j x y) 147) (j-146) (pick (x,y) s) (fun i => p (i+1)) := by
  have z := resume h (command s (p 0).2) s x y
  rw [finish,assign,ordinary_bank h,choose] at z
  exact z

theorem natural (h : Ready r j s p) :
    write r j (p 0).1 (p 0).2=run r 165 := by
  rw [write,← (actual h).1,← (actual h).2,unchanged,unchanged]

end Rule30.Fetch
