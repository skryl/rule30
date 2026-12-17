import Rule30.BobbinShuntRun

/-! Both generated operands act on actual phase-three packets. An extra high supplies exactly one low. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
open HiddenTile.Ivy.Fifo (Word line)
open Ring (Pair Bank stage tally)
open Counter (stock stockStep data inc value)
set_option Elab.async false


variable {w : Word} {p : Digit} {j k : Nat} {b : Bool}

theorem splitAtThree {u : Word} (a : (scan p u).write=3) (v : Bool) (r : Word) :
    Counter.output p (u++v::r)=Counter.output p u ++
      ((if v then [false] else [])++Counter.output 4 r) := by
  rw [Counter.output,scan.append,a,scan,pre,pre]
  change children ((scan p u).ones++((if v then [3] else [])++(scan 4 r).ones))=_
  rw [children,List.flatMap_append,List.flatMap_append]
  cases v <;> rfl

theorem change (h : w[j]?=some b) (e : p+phase j=3) (v : Bool) :
    tally p (w.set j v)+b.toNat = tally p w+v.toNat := by
  obtain ⟨r,l,_⟩ := Ring.mark h
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  have a : (scan p (w.take j)).write=3 := by rw [Counter.atPhase,l,e]
  have f (x : Bool) : ((if x then [false] else []) : Word).length=x.toNat := by cases x <;> rfl
  have g := (congrArg (Counter.output p) r).trans (splitAtThree a _ _)
  change (Counter.output p (w.set j v)).length+_= (Counter.output p w).length+_
  rw [List.set_eq_take_append_cons_drop,if_pos lt,splitAtThree a,g]
  simp only [List.length_append,f]
  omega

theorem slide (h : w[j]?=some b) (e : p+phase j=3) (v : Bool) (d : j<k) :
    tally p ((w.set j v).take k)+b.toNat = tally p (w.take k)+v.toNat := by
  rw [List.take_set]
  exact change ((List.getElem?_take_of_lt d).trans h) e v


end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
