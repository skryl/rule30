import Rule30.TwoBarringtonStreamMachine

/-!
An obstruction for these permutation tails. Two synchronized
registers receiving the same future inputs can neither merge nor
split. Thus matching an eventually successful reference reduces to
a finite register comparison if a common-tail bound is available.
The resetting stream has an even stronger property. Changing a
halting instance to a nonhalting instance requires changing
arbitrarily distant cells on the initial tape.
-/
namespace Rule30.Two.Barrington.Edits
open Feedback.Five Feedback.Five.Serial

def register (f : Input) (s : State) (n : Nat) := eval (words f n) s

theorem step_reg (f : Input) (s : State) (n : Nat) :
    register f s (n+1)=act (f n) (register f s n) := by
  rw [register,words_step,compose];rfl

theorem injective (b : Bool) (u v : State) : act b u=act b v ↔ u=v := by
  decide +revert +kernel

def same (f g : Input) (k : Nat) := ∀ j, k≤j → f j=g j

theorem common {f g : Input} {k : Nat} (h : same f g k)
    (s r : State) (n : Nat) (hn : k≤n) :
    register f s n=register g r n ↔ register f s k=register g r k := by
  induction n with
  | zero => rw [show k=0 by omega]
  | succ n ih =>
    by_cases e : k=n+1
    · rw [e]
    rw [step_reg,step_reg,h n (by omega),injective,ih (by omega)]

theorem finite {f g : Input} {s r : State} {k : Nat}
    (h : ∀ i : Int, i < -(k:Int) → Serial.start f s i=Serial.start g r i) : same f g k := by
  intro j hj
  have lo := enough j
  have a := h (Serial.site (position j)) (by unfold Serial.site;omega)
  have e : Serial.site (position j)<0 := by unfold Serial.site;omega
  rw [Serial.start,Serial.start,if_pos e,if_pos e,positive,positive] at a
  exact a

def Success (time : Nat → Nat) (target : Nat → State) (f : Input) (s : State) :=
  ∃ b, ∀ n, b≤n → register f s (time n)=target n

theorem criterion {time : Nat → Nat} (schedule : ∀ n, n≤time n)
    {target : Nat → State} {f g : Input} {s r : State} {k : Nat}
    (ref : Success time target f s) (tail : same f g k) :
    Success time target g r ↔ register f s k=register g r k := by
  obtain ⟨a,h⟩ := ref
  constructor
  · rintro ⟨b,u⟩
    let n := a+b+k
    have l := schedule n
    apply (common tail s r (time n) (by unfold n at *;omega)).mp
    rw [h n (by unfold n;omega),u n (by unfold n;omega)]
  intro eq
  refine ⟨a+k,fun n hn => ?_⟩
  have l := schedule n
  rw [← (common tail s r (time n) (by omega)).mpr eq,h n (by omega)]

theorem test {time : Nat → Nat} (schedule : ∀ n, n≤time n)
    {target : Nat → State} {f g : Input} {s r : State} {k : Nat}
    (ref : Success time target f s)
    (edits : ∀ i : Int, i < -(k:Int) → Serial.start f s i=Serial.start g r i) :
    Success time target g r ↔ register f s k=register g r k :=
  criterion schedule ref (finite edits)

end Rule30.Two.Barrington.Edits

namespace Rule30.Two.Barrington.Uniform
open Feedback.Five Feedback.Five.Serial Edits
variable {m l : Nat}

def sequence (p : Ray.Table m) (s : Ray.State m) := Stream.feed family (values p s)

theorem hit (p : Ray.Table m) (s : Ray.State m) (n : Nat) :
    run (row p s) (tick n) (place n)=true ↔
      register (sequence p s) 2 (Stream.count family n)=0 := by
  rw [row,tick,place,Stream.sample,register,sequence,Stream.aligned]
  change _ ↔ runPins (values p s) (Stream.through family n) 2=_
  rw [Stream.answer]
  cases (family n).eval (values p s) <;> decide

theorem accepted (p : Ray.Table m) (s : Ray.State m) :
    Halts (step p) (stopped p) s ↔ Success (Stream.count family) (fun _ => 0) (sequence p s) 2 := by
  simp only [stable,hit,Success]

private theorem returned (v : Atom → Bool) (n : Nat) :
    register (Stream.feed family v) 2 (Stream.history family n).length=2 := by
  have a := Stream.aligned family v n
  let p := Stream.history family n
  have t : words (Stream.feed family v) p.length=p.map (read v) := by
    unfold words
    apply List.ext_getElem (by simp)
    intro i hi hj
    have u : i<p.length := by simpa using hi
    have e := congrArg (fun z => z[i]?) a
    have c : i<List.length (List.range (Stream.count family n)) := by
      rw [List.length_range];exact Nat.lt_trans u (Stream.sizes family n).1
    change ((List.range (Stream.count family n)).map (Stream.feed family v))[i]? =
      ((p++Stream.ask (family n)).map (read v))[i]? at e
    rw [List.getElem?_map,List.getElem?_eq_getElem c,List.getElem_range,
      List.getElem?_map,List.getElem?_append_left u,List.getElem?_eq_getElem u] at e
    rw [List.getElem_map,List.getElem_range,List.getElem_map]
    exact Option.some.inj e
  rw [register,t]
  exact Stream.returned family v n

theorem distant (p : Ray.Table m) (s : Ray.State m) (q : Ray.Table l) (r : Ray.State l)
    (yes : Halts (step p) (stopped p) s) (no : ¬Halts (step q) (stopped q) r) (k : Nat) :
    ∃ i : Int, i < -(k:Int) ∧ row p s i≠row q r i := by
  apply Classical.byContradiction
  intro h
  have a : same (sequence p s) (sequence q r) k := by
    apply finite (s:=2) (r:=2)
    intro i hi
    exact Classical.byContradiction (fun e => h ⟨i,hi,e⟩)
  have e : register (sequence p s) 2 k=register (sequence q r) 2 k := by
    apply (common a 2 2 _ (Stream.bound family k)).mp
    rw [sequence,sequence,returned,returned]
  have size (n : Nat) : n≤Stream.count family n :=
    Nat.le_trans (Stream.bound family n) (Nat.le_of_lt (Stream.sizes family n).1)
  exact no ((accepted q r).mpr ((criterion size ((accepted p s).mp yes) a).mpr e))

end Rule30.Two.Barrington.Uniform
