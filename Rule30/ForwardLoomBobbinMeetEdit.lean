import Rule30.ForwardLoomBobbinMeetResult

/-! Classify all thirteen single-bit interventions on an actual
generated equality record. No edit occurs on the comparison run. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Meet
open HiddenTile.Ivy.Fifo (Word line)

theorem exactFlag (i j : Nat) :
    line source (seed i j) (date i j)=flag ↔ i=j := by
  constructor
  · intro h
    by_cases e : i=j
    · exact e
    obtain ⟨z,a,_,c⟩ := written i j
    rw [read,h,if_neg e] at a
    have len : ∀q : Digit,(scan q flag).ones.length=1 := by decide
    have g := len (phase (date i j))
    rw [a] at g
    change (z++[4]).length=1 at g
    rw [List.length_append,List.length_cons,List.length_nil] at g
    have f := (c e).2.1
    exact False.elim (f (by rw [List.length_eq_zero_iff.mp (by omega : z.length=0)];rfl))
  intro e
  subst j
  exact (arrival i).2

def flip (w : Word) (r : Fin 13) : Word := w.set r.val (!w[r.val]?.getD false)
def changed (r : Fin 13) := flip flag r
def short (r : Fin 13) : Bool := decide (r.val=0 ∨ r.val=3 ∨ r.val=5 ∨ r.val=8)

theorem single (r : Fin 13) :
    (changed r).length=13 ∧ (changed r)[r.val]?≠flag[r.val]? ∧
      ∀k : Nat,k≠r.val → (changed r)[k]?=flag[k]? := by
  have a : ∀d : Fin 13,(changed d).length=13 ∧ (changed d)[d.val]?≠flag[d.val]? := by
    decide +kernel
  refine ⟨(a r).1,(a r).2,?_⟩
  intro k h
  simp [changed,flip,List.getElem?_set,h,Ne.symm h]

theorem edits (r : Fin 13) :
    (∃t,line source (changed r) t=[]) ↔ short r=true := by
  by_cases e : short r=true
  · have h : ∀d : Fin 13,short d=true → line source (changed d) 22=[] := by
      decide +kernel
    exact iff_of_true ⟨22,h r e⟩ e
  have h : ∀d : Fin 13,short d≠true →
      let v := turns (scan 0 (changed d)) 1
      v.write=4 ∧ v.ones≠[] ∧ ∀z∈v.ones,z≠3 := by decide +kernel
  obtain ⟨a,b,c⟩ := h r e
  have g : turns (scan 0 (changed r)) 1=⟨4,(turns (scan 0 (changed r)) 1).ones⟩ :=
    congrArg (fun p => State.mk p _) a
  exact iff_of_false (fun ⟨t,l⟩ => Race.permanent g ⟨b,c⟩ t l) e

/-- Restarting at phase zero is faithful because the generated
record always arrives at that phase of the five-rule table. -/
theorem generated (i : Nat) (r : Fin 13) :
    let w := line source (seed i i) (date i i)
    phase (date i i)=0 ∧ (∃t,line source (flip w r) t=[]) ↔ short r=true := by
  dsimp only
  rw [(arrival i).2,and_iff_right (arrival i).1]
  exact edits r

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Meet
