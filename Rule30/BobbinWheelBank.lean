import Rule30.BobbinWheelWindow

/-! One movable exact-count probe per rotating group. Positions
within each bank use only the old prefix length in blocks, the
sweep number, and the fixed list of target populations. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Wheel
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
open Alphabet (Mark Page atom enc)
open Tally (Index total marked clean patch)
set_option Elab.async false


def stack : Nat → Tape
  | 0 => []
  | i+1 => group++stack i

def probes (n b : Nat) : Index → Index
  | [] => []
  | i::is => site n b i::probes n (b+scale n) is

theorem size (n j : Nat) : (layer (stack j) n).length=5*(scale n*j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [stack,layerAppend,List.length_append,length,ih,Nat.mul_succ]
    omega

theorem slots (j : Nat) : (stack j).length=4*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [stack,List.length_append,show group.length=4 from rfl,ih]
    omega

variable {p q : Index} {n b i m : Nat} {u : Word}

theorem min (g : i∈probes n b p) : site n b 0≤i := by
  induction p generalizing b with
  | nil => contradiction
  | cons k p ih =>
    rw [probes,List.mem_cons] at g
    rcases g with rfl|h
    · unfold site;omega
    have y := ih h
    unfold site at y ⊢
    omega

theorem good (g : Tally.near (n/3) p) (b : Nat) : clean (probes n b p) := by
  induction p generalizing b with
  | nil => trivial
  | cons k p ih =>
    refine ⟨⟨_,rfl⟩,?_,ih (fun _ m => g _ (List.mem_cons_of_mem k m)) _⟩
    intro h
    have y := min (n:=n) (b:=b+scale n) (p:=p) h
    have l := g k (by simp)
    have := lower n
    unfold site at y
    omega

theorem found (g : Tally.near (n/3) p) (l : m≤n/3) (h : u.length=5*(b+m)) :
    marked (u++layer (stack p.length) n) (probes n b p) (Tally.votes m p) := by
  induction p generalizing u b with
  | nil => trivial
  | cons k p ih =>
    rw [List.length_cons,stack,layerAppend]
    change _ ∧ _
    constructor
    · exact probe h l (g _ (by simp)) _
    rw [←List.append_assoc]
    exact ih (fun _ t => g _ (List.mem_cons_of_mem k t)) (b:=b+scale n)
      (by rw [List.length_append,h,length];omega)

theorem cleanJoin (e : clean p) (h : clean q) (d : ∀i∈p,i∉q) : clean (p++q) := by
  induction p with
  | nil => exact h
  | cons i p ih =>
    refine ⟨e.1,?_,ih e.2.2 (fun j m => d j (List.mem_cons_of_mem i m))⟩
    change i∉p++q
    rw [List.mem_append]
    exact fun g => g.elim e.2.1 (d _ (by simp))

theorem join {a z : Word} (h : marked u p a) (g : marked u q z) : marked u (p++q) (a++z) := by
  induction p generalizing a with
  | nil => cases a <;> first | exact g | contradiction
  | cons i p ih =>
    cases a with
    | nil => contradiction
    | cons x a => exact ⟨h.1,ih h.2⟩

theorem ordered (h : Tally.near (n/3) p) (l : m≤n/3) (b : Nat) :
    clean (fourths 0 (b+m)++probes n b p) := by
  refine cleanJoin (distinct _ _) (good h b) ?_
  intro i j k
  have y := min k
  have z := limits j
  unfold site at y
  omega


end Rule30.ForwardLoom.Bobbin.Trit.Wheel
