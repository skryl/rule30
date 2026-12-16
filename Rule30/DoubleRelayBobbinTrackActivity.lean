import Rule30.DoubleRelayBobbinTrackDensity
import Rule30.DoubleRelayBobbinTrackDichotomy

/-! A long tape has many highs and lows. Only one phase can increase
the high count. Its actual invocation therefore recurs infinitely
often in every escaping execution. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {p : CTS.Program} (x : CTS.Config p)

def Active (i : Nat) := x.phase.val=i ∧ x.tape.head?=some true
def Fires (i t : Nat) := Active (iterateSource CTS.next x t) i
def Recurs (i : Nat) := ∀t,∃n≥t,Fires x i n
def Abundant := ∀b : Nat,∃t,∀n≥t,
  b<Shape.highs (iterateSource CTS.next x n).tape ∧ b<Shape.lows (iterateSource CTS.next x n).tape

variable {x : CTS.Config p}

theorem Abundant.escapes (a : Abundant x) : Escapes x := by
  intro b
  obtain ⟨t,h⟩ := a b
  refine ⟨t,fun n l => ?_⟩
  rw [←Shape.counts]
  exact Nat.lt_of_lt_of_le (h n l).1 (Nat.le_add_right _ _)

theorem Recurs.infinite {i : Nat} (g : Recurs x i) : ¬Halts CTS.next CTS.halted x := by
  rintro ⟨k,h⟩
  obtain ⟨t,l,_,a⟩ := g k
  have e : (iterateSource CTS.next x t).tape=[] := halt_later h l
  rw [e] at a
  contradiction

namespace Shape
variable {P w : Word}

theorem abundant (h : P≠[]) (g : Escapes (launch P w)) : Abundant (launch P w) := by
  intro b
  obtain ⟨t,e⟩ := g (12*b+11)
  refine ⟨t,fun n l => ?_⟩
  have := e n l
  have := density h w n
  have := counts (iterateSource CTS.next (launch P w) n).tape
  omega

private theorem small (P : Word) (i : Fin 8) (h : i.val≠5) :
    highs ((table P).rules i)≤1 := by
  have d : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=6 ∨ i=7 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact Nat.le_refl _ | exact Nat.zero_le _

theorem no_increase {q : CTS.Config (table P)} (g : ¬Active q 5) :
    highs (CTS.next q).tape≤highs q.tape := by
  rw [CTS.next]
  cases e : q.tape with
  | nil => rw [e];exact Nat.le_refl _
  | cons b u =>
    have k : highs (b::u)=highs [b]+highs u := highs_add [b] u
    rw [k]
    cases b
    · exact Nat.le_add_left _ _
    have d : q.phase.val≠5 := fun h => g ⟨h,by rw [e];rfl⟩
    change highs (u++(table P).rules q.phase)≤1+highs u
    rw [highs_add,Nat.add_comm 1]
    exact Nat.add_le_add_left (small P q.phase d) _

theorem variable_recurs {q : CTS.Config (table P)} (h : Abundant q) : Recurs q 5 := by
  intro t
  apply Classical.byContradiction
  intro e
  have f (n : Nat) (l : t≤n) : ¬Active (iterateSource CTS.next q n) 5 :=
    fun d => e ⟨n,l,d⟩
  let b := highs (iterateSource CTS.next q t).tape
  have k (i : Nat) : highs (iterateSource CTS.next q (t+i)).tape≤b := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      rw [Nat.add_succ,iter_next]
      exact Nat.le_trans (no_increase (f _ (by omega))) ih
  obtain ⟨j,d⟩ := h b
  exact Nat.not_lt_of_le (k j) (d _ (by omega)).1

end Shape

namespace Binary
variable {n : Nat} (p : Weave.Counter.Program (Fin n)) (s : Two.Config (Fin n))

theorem nonempty_payload : payload p≠[] := by
  rw [←List.length_pos_iff,payload,Alphabet.program_length]
  exact (Weave.Counter.Small.symbols n).size_pos _

theorem abundant : Abundant (CTS.initial (source p) (input p s)) ↔
    ¬Halts (Two.step p) (Two.stopped p) s :=
  ⟨fun h => (escapes p s).mp h.escapes,fun h =>
    Shape.abundant (w:=word p s) (nonempty_payload p) ((escapes p s).mpr h)⟩

theorem variable_recurs : Recurs (CTS.initial (source p) (input p s)) 5 ↔
    ¬Halts (Two.step p) (Two.stopped p) s :=
  ⟨fun h e => h.infinite ((correct p s).mpr e),fun h =>
    Shape.variable_recurs (P:=payload p) ((abundant p s).mpr h)⟩

end Binary
end Rule30.DoubleRelay.Bobbin.Track
