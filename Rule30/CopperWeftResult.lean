import Rule30.CopperWeftString

/-! An all-time alarm for arbitrary Lace operands with one independently supplied mask per bit. The proof covers the comparison circuit and its prefixes, not a general queue simulation. -/
namespace Rule30.Copper.Weft
open ForwardLoom.Switch
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
set_option Elab.async false

open ForwardLoom.Bobbin.Fifo hiding State
open ForwardLoom.Bobbin.Fifo.Lace (Pairs)
open Rotor.Front.Pair.Compass.Queue.Flare (first rings)

def agree : Pairs → Bool
  | [] => true
  | (a,b)::u => (a==b) && agree u

theorem accept (u : Pairs) : agree u=true ↔ Lace.same u := by
  induction u with
  | nil => simp [agree,Lace.same]
  | cons p u ih =>
    obtain ⟨a,b⟩ := p
    simp only [agree,Bool.and_eq_true,beq_iff_eq,ih,Lace.same,List.map_cons,List.cons.injEq]

def mark (g : Bool) : State := if g then .first else .second

theorem update (u : Pairs) (g : Bool) :
    (commands u).foldl applyTo (mark g)=mark (g && agree u) := by
  induction u generalizing g with
  | nil => cases g <;> rfl
  | cons p u ih =>
    obtain ⟨a,b⟩ := p
    rw [pair,List.foldl_cons,List.foldl_cons,agree,←Bool.and_assoc,←ih]
    have e : applyTo (applyTo (mark g) (store a)) (check b)=mark (g && (a==b)) := by
      cases a <;> cases b <;> cases g <;> rfl
    rw [e]

theorem accepted (u : Pairs) :
    (commands u).foldl applyTo .first=.first ↔ Depth.stops (Lace.start u) := by
  rw [Depth.stops,Lace.equality,←accept,show State.first=mark true from rfl,
    update,Bool.true_and]
  cases agree u <;> decide

theorem width (u : Pairs) : (commands u).length=2*u.length := by
  rw [commands,scriptSize,digitsSize]

/-- After each prefix, one raw cell carries the conjunction of every check so far. -/
theorem progress (u v : Pairs) :
    run (encoding.row (digits (u++v))) (tick (2*u.length))
      (place (2*(u++v).length) (2*u.length)+4)=agree u := by
  have h := (read (commands u) (commands v) .first).1
  rw [←append,width,width,show State.first=mark true from rfl,update,Bool.true_and] at h
  rw [install]
  have z : decide (mark (agree u)=mark true)=agree u := by cases agree u <;> decide
  rw [z] at h
  exact h

/-- Compile two reference rows using the width alone. At installation each site selects
between these two constants using just its own designated input bit. -/
def pick (u : List Bool) : Row := fun i =>
  let a := u[owner u.length i]?.getD false
  line (List.replicate u.length a) i

theorem masks (u : List Bool) : pick u=encoding.row u := by
  rw [install]
  funext i
  symm
  apply literal
  · simp
  by_cases h : owner u.length i<u.length
  · simp [List.getElem?_eq_getElem h,List.getElem?_replicate,h]
  simp [List.getElem?_eq_none (Nat.le_of_not_lt h),List.getElem?_replicate,h]

theorem correct (u : Pairs) :
    let x := encoding.row (digits u)
    (Depth.stops (Lace.start u) ↔ rings x) ∧
    (Depth.stops (Lace.start u) → first x (date (2*u.length)+16)) ∧
    (¬Depth.stops (Lace.start u) → ¬rings x) := by
  have g := alarm (commands u) .first
  rw [width] at g
  dsimp only
  rw [install,←accepted]
  refine ⟨⟨fun a => (g.1 a).rings,?_⟩,g⟩
  exact fun r => Classical.byContradiction fun e => g.2 e r

end Rule30.Copper.Weft
