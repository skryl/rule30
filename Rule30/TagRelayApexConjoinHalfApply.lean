import Rule30.TagRelayApexConjoinHalfCode

/-! Two adjacent cells contain the sum and carry. There is a
second copy three ticks later, one cell further west. For the
cross-checks below only these two sites are ever changed. -/
namespace Rule30.TagRelay.Apex.Conjoin.Half
open HiddenTile.Fir (view)
open Rule30.Packet (Has)
open Routing.Op (LeftEq)

def change (x : Row) (j : Int) (flag : Bool) := if flag then Recurrent.toggle x j else x

/-- First write the sum and clear an unwanted carry. -/
def paint (x : Row) (d : Value) :=
  change (change x 76 (x 76 != low d)) 77 (x 77 && !high d)

/-- Set the second carry if still missing after three ticks. -/
def write (x : Row) (d : Value) :=
  let y := run (paint x d) 3
  change y 76 (!(y 76) && high d)

def Pair (x : Row) (j : Int) (i : Value) := x j=low i ∧ x (j+1)=high i

variable {x : Row} {i d : Value} {a j : Int} {n v : Nat}

private theorem adjusted (g : Has x a n v) (j : Nat) (b : Bool) :
    Has (change x (a+j) b) a n (adjust v j b) := by
  cases b
  · exact g
  · exact Recurrent.changed g j

theorem pair (g : Has x (-141) 239 (before i)) : Pair x 76 i :=
  ⟨(g 217 (by decide)).symm.trans (sampled i).1,(g 218 (by decide)).symm.trans (sampled i).2⟩

theorem painted (g : Has x (-141) 239 (before i)) (d : Value) :
    Has (run (paint x d) 3) (-138) 233 (later i d) := by
  have p : x 76=low i ∧ x 77=high i := pair g
  rw [paint,p.1,p.2]
  exact (adjusted (adjusted g 217 (low i != low d)) 218 (high i && !high d)).after 3 (by decide)

theorem pairAgain (g : Has x (-141) 239 (before i)) (d : Value) :
    let y := run (paint x d) 3
    y 75=low d ∧ y 76=(high i && high d) :=
  ⟨((painted g d) 213 (by decide)).symm.trans (sampledAgain i d).1,
   ((painted g d) 214 (by decide)).symm.trans (sampledAgain i d).2.1⟩

theorem written (g : Has x (-141) 239 (before i)) (d : Value) :
    Has (write x d) (-138) 233 (after i d) := by
  rw [write]
  rw [(pairAgain g d).2,show (!(high i && high d) && high d)=(!high i && high d) by
    cases high i <;> cases high d <;> rfl]
  exact adjusted (painted g d) 214 (!high i && high d)

theorem reread (g : Has x (-141) 239 (before i)) (d : Value) :
    Pair (write x d) 75 d :=
  ⟨((written g d) 213 (by decide)).symm.trans (sampledAgain i d).2.2.1,
   ((written g d) 214 (by decide)).symm.trans (sampledAgain i d).2.2.2⟩

theorem first_stable (h : Pair x 76 i) : paint x i=x := by
  change x 76=low i ∧ x 77=high i at h
  simp [paint,h.1,h.2,change]

theorem stable (g : Has x (-141) 239 (before i)) : write x i=run x 3 := by
  rw [write]
  rw [(pairAgain g i).2,first_stable (pair g)]
  simp [change]

theorem actual (g : Has x (-141) 239 (before i)) :
    Pair x 76 i ∧ Pair (run x 3) 75 i :=
  ⟨pair g,stable g ▸ reread g i⟩

private theorem fixed (x : Row) (b : Bool) (h : j≠a) : change x a b j=x j := by
  cases b <;> simp [change,Recurrent.toggle,h]

theorem fixed_first (x : Row) (d : Value) (p : j≠76) (q : j≠77) :
    paint x d j=x j := by
  rw [paint,fixed _ _ q,fixed _ _ p]

theorem fixed_second (x : Row) (d : Value) (p : j≠76) :
    write x d j=run (paint x d) 3 j := by
  rw [write,fixed _ _ p]

theorem fixed_lower (x : Row) (d : Value) :
    LeftEq (view (write x d) (-138)) (view (run x 3) (-138)) := by
  intro j l
  rw [view,view,fixed_second _ _ (by omega)]
  exact light_cone fun k _ t => fixed_first _ _ (by omega) (by omega)

theorem suppress (x : Row) (l : Pair x 76 1) :
    write x 0=run (Recurrent.toggle x 76) 3 := by
  change x 76=true ∧ x 77=false at l
  rw [write,paint,l.1,l.2]
  simp [high,change,low]

theorem avert (x : Row) (l : Pair x 76 2) :
    write x 0=run (Recurrent.toggle x 77) 3 := by
  change x 76=false ∧ x 77=true at l
  rw [write,paint,l.1,l.2]
  simp [high,change,low]

end Rule30.TagRelay.Apex.Conjoin.Half
