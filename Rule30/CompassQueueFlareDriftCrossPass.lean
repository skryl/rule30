import Rule30.CompassQueueFlareDriftGridResume

/-! A compositional sweep of the (0,01) queue. The live part of a sweep never reads generated letters early. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Scan (pairs zeros low high source)
open Duet (Cfg Word)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {a b c : Bool} {u v w : Word} {d f g : Cfg}

def stepN (c : Cfg) (j : Nat) := iterateSource CTS.next c j
def Transit (d : Cfg) (n : Nat) (f : Cfg) :=
  stepN d n=f ∧ ∀j<n,¬CTS.halted (stepN d j)

theorem splitAt (d : Cfg) (i j : Nat) : stepN d (i+j)=stepN (stepN d i) j := by
  induction i generalizing d with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add];exact ih _

theorem Transit.refl (d : Cfg) : Transit d 0 d :=
  ⟨rfl,fun _ h => False.elim (by omega)⟩

theorem Transit.trans (l : Transit d m f) (h : Transit f n g) : Transit d (m+n) g := by
  constructor
  · rw [splitAt,l.1,h.1]
  intro j b
  by_cases z : j<m
  · exact l.2 j z
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt z)
  rw [splitAt,l.1]
  exact h.2 _ (by omega)

theorem Transit.first (l : Transit d m f) (h : CTS.halted f) :
    First (fun j => CTS.halted (stepN d j)) m := ⟨by dsimp only;rw [l.1];exact h,l.2⟩

theorem Transit.always (l : Transit d m f) (h : ∀j,¬CTS.halted (stepN f j)) :
    ∀j,¬CTS.halted (stepN d j) := by
  intro j
  by_cases a : j<m
  · exact l.2 j a
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt a)
  rw [splitAt,l.1];exact h i

def cfg (b : Bool) := if b then Scan.high else Scan.low
def Pass (a : Bool) (u : Word) (b : Bool) (v : Word) :=
  ∀w,Transit (cfg a (u++w)) u.length (cfg b (w++v))

theorem Pass.thenPass {s : Word} (l : Pass a u b v) (h : Pass b w c s) :
    Pass a (u++w) c (v++s) := by
  intro r
  rw [List.length_append,List.append_assoc]
  have g := l (w++r)
  rw [List.append_assoc] at g
  have k := h (r++v)
  rw [List.append_assoc r v] at k
  exact g.trans k

theorem Pass.done (l : Pass a u b v) : Transit (cfg a u) u.length (cfg b v) := by
  simpa using l []

theorem bitPass (a b : Bool) :
    Pass a [b] (!a) (if b then (if a then [false,true] else [false]) else []) := by
  intro w
  constructor
  · cases a <;> cases b
    · simp only [Bool.false_eq_true,if_false,List.append_nil];rfl
    · rfl
    · simp only [Bool.false_eq_true,if_false,List.append_nil];exact Scan.high_zero _
    exact Scan.high_one _
  intro j l
  have : j=0 := by simp at l;omega
  subst j
  intro h
  cases a <;> cases h

theorem emptyPass (a : Bool) : Pass a [] a [] := fun w => by
  rw [List.nil_append,List.append_nil];exact Transit.refl _

theorem pairsJoin (m n : Nat) : pairs m++pairs n=pairs (m+n) := by
  induction m with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih => rw [pairs,List.cons_append,List.cons_append,ih,Nat.succ_add,pairs]

theorem zerosJoin (m n : Nat) : zeros m++zeros n=zeros (m+n) := by
  induction m with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih => rw [zeros,List.cons_append,ih,Nat.succ_add,zeros]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross
