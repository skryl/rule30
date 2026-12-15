import Rule30.ForwardLoomSieveResult

/-! Two routes of equal physical width differing by exactly
64 ticks, a power of two. They both restore phase zero. -/
namespace Rule30.ForwardLoom.Toll
open Weave Weave.Block

abbrev Bits := List Bool
def path (b : Bool) := if b then List.replicate 69 erase
  else List.replicate 14 weigh ++ List.replicate 55 turn ++ [erase]

def front := triple true ++ [erase]
def route (w : Bits) := w.flatMap path
def line (w : Bits) := front ++ route w
def cells (n : Nat) := 5178+89217*n
def price (n : Nat) := 4666+68798*n

set_option maxRecDepth 4000 in
theorem block (b : Bool) :
    width (path b)=89217 ∧ state (path b) false=false ∧
    time (path b) false=68798+64*b.toNat := by
  cases b <;> decide +kernel

theorem lead (s : Bool) :
    width front=5178 ∧ state front s=false ∧ duration front s=4666+34*s.toNat := by
  cases s <;> decide +kernel

theorem travel (w : Bits) :
    width (route w)=89217*w.length ∧ state (route w) false=false ∧
    time (route w) false=68798*w.length+64*w.count true := by
  induction w with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b w ih =>
    have h := block b
    rw [show route (b::w)=path b++route w from rfl,width_add,state_add,time_add,
      h.1,h.2.1,h.2.2,ih.1,ih.2.1,ih.2.2,List.length_cons,List.count_cons]
    cases b <;> simp <;> omega

theorem size (w : Bits) : width (line w)=cells w.length := by
  rw [line,width_add,(travel w).1,(lead true).1];rfl

theorem times (w : Bits) (s : Bool) :
    state (line w) s=false ∧
    duration (line w) s=price w.length+64*w.count true+34*s.toNat := by
  have h := lead s
  unfold duration at h
  rw [line,state_add,duration,time_add,h.2.1,(travel w).2.1,(travel w).2.2,price]
  exact ⟨rfl,by omega⟩

theorem length_bound (w : Bits) : price w.length+64*w.count true≤cells w.length := by
  have e := List.count_le_length (l:=w) (a:=true)
  unfold price cells
  omega

end Rule30.ForwardLoom.Toll
