import Rule30.QuickIslandsRingWall

/-! A finite sequence of arbitrary Islands operations followed
by the repeating readout of the final register. -/
namespace Rule30.Quick.Islands.Ring
open Decade (Rail packed)

abbrev Script := List Op

def west : Script → Rail
  | [] => terminal
  | a::p => a.west (west p)

def patch (p : Script) := 3608+34560*p.length

theorem joined (p : Script) : Aligned (west p) (patch p) := by
  induction p with
  | nil => exact aligned
  | cons a p ih =>
    rw [west,Op.west,before,span,patch,List.length_cons,Nat.mul_succ,←Nat.add_assoc]
    exact ih.extend _ _ _

def armed (p : Script) (v : Bool) (x : Row) := State (west p) v x

def initial (p : Script) := packed (west p) (seed false)

theorem load (p : Script) : armed p false (initial p) := ⟨_,loaded _,rfl⟩

def value : Script → Bool → Bool
  | [], v => v
  | a::p, v => value p (a.next v)

def event : Script → Bool → Nat → Prop
  | [], v, t => v=true ∧ signal t
  | a::p, v, t => if t<240 then a.report v=true ∧ t=77
    else event p (a.next v) (t-240)

variable {p q : Script} {v : Bool} {x : Row} {o : Op}

theorem execute (h : armed (o::p) v x) :
    armed p (o.next v) (run x 240) ∧
    (∀ t<240,watch.fires (run x t) ↔ o.report v=true ∧ t=77) ∧
    run x 60 7=(v ^^ o.first) := by
  have a := Islands.step o.first o.second (r:=west p) h
  refine ⟨a.2.1,?_,a.2.2.read.1⟩
  intro t l
  rw [a.1 _ l,Op.report,Bool.and_eq_true,and_assoc]
  cases (v ^^ o.first) <;> simp

theorem exact (h : armed p v x) (t : Nat) : watch.fires (run x t) ↔ event p v t := by
  induction p generalizing x v t with
  | nil => exact blink h _
  | cons a p ih =>
    obtain ⟨y,m,_⟩ := execute h
    rw [event]
    split
    · exact m _ (by assumption)
    rw [←ih y,←run_add,Nat.add_sub_of_le (by omega)]

theorem carry (h : armed (p++q) v x) :
    armed q (value p v) (run x (240*p.length)) := by
  induction p generalizing x v with
  | nil => exact h
  | cons a p ih =>
    rw [value,List.length_cons,Nat.mul_succ,Nat.add_comm,run_add]
    exact ih (execute h).1

theorem stored (h : armed p v x) :
    State terminal (value p v) (run x (240*p.length)) :=
  carry (p:=p) (q:=[]) (by rw [List.append_nil];exact h)

theorem future (h : armed p v x) (t : Nat) :
    watch.fires (run x (240*p.length+t)) ↔ value p v=true ∧ signal t := by
  rw [run_add,blink (stored h)]

theorem arrival (h : armed (o::p) v x) : run x 11 0=(!o.first) := by
  obtain ⟨x,g,rfl⟩ := h
  rw [west,Op.west,phase,together,start]
  cases e : o.first
  · rw [if_neg (by decide),idle,together,pair,together]
    exact (rest_quiet g).legal.pin _ 11 (by decide)
  rw [if_pos rfl,changeBit,together]
  exact (switch_quiet g).legal.pin _ 11 (by decide)

end Rule30.Quick.Islands.Ring
