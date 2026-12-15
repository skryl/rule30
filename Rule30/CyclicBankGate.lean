import Rule30.CyclicBankKeep

/-! Two more slots at a second stationary receiver. The stored letters
gate separate physical 11 and 00 templates. Exactness includes startup
and every tick between arrivals. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

/-- The second read station is 34 cells east of the first. -/
def east (x : Row) : Row := fun j => x (j+34)
def nextClock (x : Row) := clock (east x)

theorem laterRow (s : Bank) (t : Nat) : east (run (row s) (t+34))=run (row s) t := by
  rw [run_add]
  have h := returnLayer s t
  have r : Ruler.frame (run (row s) t) (17+17)=run (row s) t := by
    rw [Ruler.add,h,h]
  exact r

private theorem early (q : Fin 34) (r : Record) :
    let a (j : Nat) := view (q.val%17) (j+34-q.val) r
    (!a 267 && a 271 && !a 279 && !a 296 && !a 297)=false := by
  cases r;decide +revert +kernel

theorem nextClock.exact (s : Bank) (t : Nat) :
    nextClock (run (row s) t)=decide (t%272=43) := by
  by_cases b : t<34
  · have h (j : Nat) (l : 267≤j) (m : j≤297) :
        east (run (row s) t) ↑j=view (t%17) (j+34-t) (s 0) := by
      have v := read s (t/17) 0 (t%17) (j+34-t) (by omega)
      rw [Nat.div_add_mod,show -272*(0:Int)+↑t+↑(j+34-t:Nat)=(j:Int)+34 by omega] at v
      exact v
    have u := early ⟨t,b⟩ (s 0)
    dsimp only at u
    rw [←h 267 (by decide) (by decide),←h 271 (by decide) (by decide),
      ←h 279 (by decide) (by decide),←h 296 (by decide) (by decide),
      ←h 297 (by decide) (by decide)] at u
    rw [decide_eq_false (by omega)]
    exact u
  obtain ⟨u,rfl⟩ : ∃ u, t=u+34 := ⟨t-34,by omega⟩
  rw [nextClock,laterRow,clock.exact]
  exact decide_eq_decide.mpr (by omega)

def Template (x : Row) :=
  x 265=true ∧ x 266=true ∧ x 267=false ∧ x 268=false

private theorem constant (r : Record) :
    view 9 256 r=true ∧ view 9 257 r=true ∧ view 9 258 r=false ∧ view 9 259 r=false := by
  cases r;decide +revert +kernel

theorem template (s : Bank) (i : Nat) :
    Template (run (row s) (272*i+9)) := by
  obtain ⟨a,b,c,d⟩ := constant (s i)
  refine ⟨Eq.trans ?_ ((read s (16*i) i 9 256 (by decide)).trans a),
    Eq.trans ?_ ((read s (16*i) i 9 257 (by decide)).trans b),
    Eq.trans ?_ ((read s (16*i) i 9 258 (by decide)).trans c),
    Eq.trans ?_ ((read s (16*i) i 9 259 (by decide)).trans d)⟩
  all_goals congr 1 <;> omega

def act (a b : Bool) : List Bool :=
  (if a then [true,true] else []) ++ (if b then [false,false] else [])

def applyPair : List Bool → List Bool
  | [a,b] => act a b
  | _ => []

/-- The input bits and the two constant pairs are all actual cells.
The test and concatenation describe interpretation of marked slots. -/
def collect (x : Row) : List Bool :=
  if clock x && x 246 then
    (if x 244 then [x 265,x 266] else []) ++ (if x 245 then [x 267,x 268] else [])
  else []

def second (x : Row) := collect (east x)

theorem Template.use {x : Row} (h : Template x) :
    collect x=applyPair (receive x) := by
  obtain ⟨a,b,c,d⟩ := h
  rw [collect,receive,occupied,a,b,c,d]
  change (if clock x && x 246 then _ else _) = applyPair (if clock x then
    if x 246 then [x 244,x 245] else [] else [])
  cases clock x <;> cases x 246 <;> rfl

theorem second.exact (s : Bank) (t : Nat) :
    second (run (row s) t)=if t%272=43 then applyPair (emit (s ↑(t/272))) else [] := by
  by_cases b : t%272=43
  · let i := t/272
    have e : t=272*i+9+34 := by unfold i;omega
    rw [if_pos b]
    change _=applyPair (emit (s i))
    conv => lhs;rw [e,second,laterRow,(template s i).use,receive.exact,if_pos (by omega),
      show (272*i+9)/272=i by omega]
  have f : clock (east (run (row s) t))=false := by
    rw [←nextClock.eq_def,nextClock.exact,decide_eq_false b]
  rw [if_neg b,second,collect,f];rfl

end Rule30.CyclicBank
