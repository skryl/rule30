import Rule30.DispatchWrite

/-!
Work backwards from the required value of each unused cell. Start
with two common columns on the command's far edge. Each new column
depends only on those just to its right and the desired output bit.
This gives the entire unused material in one initial row.
-/
namespace Rule30.Rotor.Front.Pair.Dispatch
open Ruler
open Pulse (address place address_place place_address)

abbrev Plan := Nat → Bool × Bool

def second (i : Nat) : Bool := decide (i%2=1)

def datum (p : Plan) (i : Nat) :=
  if second i then (p (i/2)).2 else (p (i/2)).1

def back (n : Nat) (final : Bool) (right far : Nat → Bool) : Nat → Bool
  | 0 => final
  | k+1 => back n final right far k ^^ (right (n-1-k) || far (n-1-k))

def makeColumn (n : Nat) (final : Bool) (right far : Nat → Bool) (t : Nat) :=
  back n final right far (n-t)

theorem makeColumn.end_at (n : Nat) (final : Bool) (right far : Nat → Bool) :
    makeColumn n final right far n=final := by rw [makeColumn,Nat.sub_self,back]

theorem makeColumn.step (n : Nat) (final : Bool) (right far : Nat → Bool)
    {t : Nat} (lt : t<n) :
    makeColumn n final right far (t+1)=
      (makeColumn n final right far t ^^ (right t || far t)) := by
  rw [makeColumn,makeColumn,show n-t=n-(t+1)+1 by omega,back,
      show n-1-(n-(t+1))=t by omega,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

def supply (p : Plan) (i : Nat) (j : Nat) : Nat → Bool :=
  match j with
  | 0 => fun t => (edges (second i)).testBit (2*t+1)
  | 1 => fun t => (edges (second i)).testBit (2*t)
  | d+2 => makeColumn 1170
      (if h : d<1477 then (card (second (i+1)) (datum p (i+1))).testBit (1476-d)
       else supply p (i+1) (d-1477+2) 0)
      (supply p i (d+1)) (supply p i d)
termination_by j
decreasing_by all_goals omega

def material (p : Plan) (i d : Nat) :=
  if d<1477 then (card (second i) (datum p i)).testBit (1476-d)
  else supply p i (d-1477+2) 0

theorem supply.target (p : Plan) (i d : Nat) :
    supply p i (d+2) 1170=material p (i+1) d := by
  rw [supply,makeColumn.end_at,material]
  split <;> simp_all

theorem supply.next (p : Plan) (i d : Nat) {t : Nat} (lt : t<1170) :
    supply p i (d+2) (t+1)=
      (supply p i (d+2) t ^^ (supply p i (d+1) t || supply p i d t)) := by
  rw [supply]
  exact makeColumn.step _ _ _ _ lt

def Active (p : Plan) (i : Nat) (s : State) (y : Row) : Prop :=
  Face s y ∧ ∀ j, j< -2457 → y j=material p i (address j)

def Trace (op : Bool) (r : Nat → Row) : Prop :=
  (∀ t, t<1170 → Fits (r t) (-3934) 2 (edges op >>> (2*t))) ∧
  ∀ t, t<1170 → ∀ j, j< -3934 →
    r (t+1) j=(r t j ^^ (r t (j+1) || r t (j+2)))

variable {p : Plan} {i : Nat} {s : State} {y : Row} {r : Nat → Row}

theorem Active.entry (h : Active p i s y) :
    Entry s (second i) (datum p i) y := by
  apply enter h.1
  intro k hk
  rw [h.2 _ (by omega),material,if_pos (by unfold address;omega),
      show 1476-address (-3934+k)=k by unfold address;omega]

private theorem Trace.sides (tr : Trace (second i) r) (p : Plan)
    {t : Nat} (lt : t<1170) (j : Nat) (early : j<2) :
    r t (-3933-j)=supply p i j t := by
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · have h := tr.1 t lt 1 (by decide)
    rw [Nat.testBit_shiftRight] at h
    rw [supply];exact h
  have h := tr.1 t lt 0 (by decide)
  rw [Nat.testBit_shiftRight,Nat.add_zero] at h
  rw [supply];exact h

private theorem Trace.propagate (tr : Trace (second i) r) (h : Active p i s (r 0))
    {t : Nat} (le : t≤1170) (d : Nat) :
    r t (-3935-d)=supply p i (d+2) t := by
  induction t generalizing d with
  | zero =>
    rw [h.2 _ (by omega),material,if_neg (by unfold address;omega),
        show address (-3935-d)-1477=d by unfold address;omega]
  | succ t ih =>
    have prev (j : Nat) : r t (-3933-j)=supply p i j t := by
      by_cases lt : j<2
      · exact tr.sides _ (by omega) j lt
      have v := ih (by omega) (j-2)
      rw [show (-3935:Int)-↑(j-2:Nat)= -3933-j by omega,Nat.sub_add_cancel (by omega)] at v
      exact v
    rw [tr.2 _ (by omega) _ (by omega),supply.next _ _ _ (by omega),ih (by omega),
      show (-3935:Int)-d+1= -3933-↑(d+1:Nat) by omega,
      show (-3935:Int)-d+2= -3933-d by omega,prev,prev]

theorem Trace.finish (tr : Trace (second i) r) (h : Active p i s (r 0))
    {s' : State} (out : Face s' (shift (r 1170) (-1477))) :
    Active p (i+1) s' (shift (r 1170) (-1477)) := by
  refine ⟨out,fun j hi => ?_⟩
  rw [shift,show j+ -1477= -3935-↑(address j) by unfold address;omega,
      tr.propagate h (by decide),supply.target]

theorem Trace.ordinary {op : Bool} (h : Columns (edges op) 1170 y (-3934)) :
    Trace op (frame y) := by
  refine ⟨h,fun _ _ _ _ => ?_⟩
  rw [add,tick]

def compareRun (y : Row) (b g : Bool) : Nat → Row := fun t =>
  if t<61 then frame y t else frame (edited (frame y 61) b g) (t-61)

theorem Trace.compare {b g : Bool}
    (h : Columns chooseEdges 61 y (-3934))
    (k : Columns (chooseEdges >>> 122) 1109 (edited (frame y 61) b g) (-3934)) :
    Trace true (compareRun y b g) := by
  constructor
  · intro t lt
    rw [compareRun]
    split
    · exact h t (by omega)
    have v := k (t-61) (by omega)
    rw [← Nat.shiftRight_add,show 122+2*(t-61)=2*t by omega] at v
    exact v
  intro t _ j lo
  by_cases a : t<60
  · simp only [compareRun,if_pos (show t+1<61 by omega),if_pos (show t<61 by omega)]
    rw [add,tick]
  by_cases e : t=60
  · subst t
    simp only [compareRun,if_pos (show 60<61 by decide),if_neg (show ¬60+1<61 by decide),
      show 60+1-61=0 by rfl,origin,edited,if_neg (show j≠ -2531 by omega),
      if_neg (show j≠ -2532 by omega)]
    rw [show 61=60+1 by rfl,add,tick]
  simp only [compareRun,if_neg (show ¬t+1<61 by omega),if_neg (show ¬t<61 by omega)]
  rw [show t+1-61=t-61+1 by omega,add,tick]

end Rule30.Rotor.Front.Pair.Dispatch
