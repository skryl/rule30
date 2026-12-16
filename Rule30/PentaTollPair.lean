import Rule30.PentaTollBinaryEdit

/-! One complete two-input gate per turn. Each input is an
independent physical query. A report on one turn does not block
or force a later report. -/
namespace Rule30.Penta.Toll.Binary.Pair
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false

abbrev Data := Nat → Bool × Bool
abbrev Logic := Nat → Function
def load (b : Bool) : Op := (b,fun _ y => y)
def pass : Op := (false,fun x _ => x)
def pad := List.replicate 57 pass
def feed (f : Logic) (v : Data) : Feed := fun i =>
  ⟨load (v i).1::((v i).2,f i)::pad,by rw [List.length_cons,List.length_cons,pad,List.length_replicate]⟩
def out (f : Logic) (v : Data) (i : Nat) := f i (v i).1 (v i).2
def input (f : Logic) (v : Data) := board (feed f v) false

theorem quiet (d : Bool) : pad.foldl value d=d := by
  have a (n : Nat) : (List.replicate n pass).foldl value d=d := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ];exact ih
  exact a _

theorem acted (f : Logic) (v : Data) (i : Nat) (d : Bool) :
    (block (feed f v) i).foldl value d=out f v i := quiet _

theorem actual (f : Logic) (v : Data) (i : Nat) :
    reg (feed f v) false (i+1)=out f v i := acted ..

theorem reads (f : Logic) (v : Data) (i : Nat) :
    let x := input f v
    let t := period*i
    run x t (-1)=(v i).1 ∧ run x (t+169) (-75)=(v i).1 ∧
    run x (t+169) (-79)=(v i).2 ∧
    run x (t+208) (-89)=((v i).2==(v i).1) ∧
    run x (t+338) (-153)=out f v i ∧ run x (mark i) (-5590)=(!out f v i) := by
  have a := contact (u:=feed f v) (i:=i) (v:=[]) (a:=load (v i).1)
    (w:=((v i).2,f i)::pad) rfl false
  have b := contact (u:=feed f v) (i:=i) (v:=[load (v i).1]) (a:=((v i).2,f i))
    (w:=pad) rfl false
  have q := (begins (feed f v) false).pulse (runs _ _) i
  rw [signal,actual] at q
  refine ⟨a.1,a.2.2.2.2.2.2.1,b.1,?_,?_,?_⟩
  · rw [show period*i+208=period*i+169+39 by omega];exact b.2.2.2.2.2.1
  · rw [show period*i+338=period*i+169+169 by omega];exact b.2.2.2.2.2.2.1
  exact q.trans (by cases out f v i <;> decide)

theorem sounds (f : Logic) (v : Data) (t : Nat) :
    plate.fires (run (input f v) t) ↔ ∃i,t=anchor i ∧ out f v i=true := by
  rw [input,(reports ..).1]
  simp only [actual]

theorem emitted (f : Logic) (v : Data) (i : Nat) :
    plate.fires (run (input f v) (anchor i)) ↔ out f v i=true := by
  rw [sounds]
  constructor
  · rintro ⟨k,q,h⟩
    rw [show i=k by unfold anchor period at q;omega]
    exact h
  exact fun h => ⟨i,rfl,h⟩

end Rule30.Penta.Toll.Binary.Pair
