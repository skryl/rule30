import Rule30.ForwardLoomBobbinExitRead

/-! A diagnostic changes the single generated high-register bit,
holding the rest of the counter frame fixed. The first phase seen
by the decoder follows that replacement. Later phases need not. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter.Exit
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

theorem marker {x : Word} (g : (scan 1 x).write=3) (b : Bool) (y : Word) :
    output 1 (x++b::y)=output 1 x ++ ((if b then [false] else [])++output 4 y) := by
  rw [output,scan.append,g,scan,pre,pre]
  change children ((scan 1 x).ones++((if b then [3] else [])++(scan 4 y).ones))=_
  rw [children,List.flatMap_append,List.flatMap_append]
  cases b <;> rfl

theorem enter (a : Bool) :
    (scan 4 (output 1 (cell 0 false (a,true)))).write=if a then 2 else 1 := by
  have e := paths a
  have f := congrArg List.head? e
  rw [inlet,show (if a then ([4,2,2,1,2] : Tape) else [4,1,1,3,4])=
      4::(if a then [2,2,1,2] else [1,1,3,4]) by cases a <;> rfl,
    Action.act,List.head?_cons] at f
  apply Option.some.inj
  exact f.trans (by cases a <;> rfl)

theorem causal (a b : Bool) :
    (scan 4 (output 1 ((cell 0 false (a,true)).set 8377 b))).write=
      if b then 2 else 1 := by
  let w := cell 0 false (a,true)
  have v : w[8377]?=some a := by
    have x := (point (checked 0 (a,true)).2.1 [] []).1
    have e : page 0 ([]++[(a,true)])=w++trailer 0 := by simp [w,page,body]
    rw [e,show work []+high 0=8377 from rfl,
      List.getElem?_append_left (by unfold w;rw [cellLength];decide),
      show data 0 (a,true)=(a,false) by cases a <;> rfl] at x
    exact x
  obtain ⟨r,l,_⟩ := Ring.mark v
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp v
  have g : (scan 1 (w.take 8377)).write=3 := by rw [atPhase,l];rfl
  let u := output 1 (w.take 8377)
  let y := output 4 (w.drop (8377+1))
  have f (d : Bool) :
      (scan 4 (u++((if d then [false] else [])++y))).write=
        (4+phase (u.length+y.length))+phase d.toNat := by
    rw [atPhase,List.length_append,List.length_append,
      show ((if d then [false] else []) : Word).length=d.toNat by cases d <;> rfl,
      Nat.add_comm d.toNat,←Nat.add_assoc,
      show ∀m k,phase (m+k)=phase m+phase k from fun _ _ => Fin.ext (Nat.add_mod _ _ _)]
    exact (show ∀i j : Digit,4+(i+j)=4+i+j by decide) _ _
  have h := enter a
  have t : output 1 w=u++((if a then [false] else [])++y) :=
    (congrArg (output 1) r).trans (marker g _ _)
  change (scan 4 (output 1 w)).write=_ at h
  rw [t,f] at h
  change (scan 4 (output 1 (w.set 8377 b))).write=_
  rw [List.set_eq_take_append_cons_drop,if_pos lt,marker g,f]
  exact (show ∀i : Digit,∀k d : Bool,i+phase k.toNat=(if k then 2 else 1) →
    i+phase d.toNat=(if d then 2 else 1) by decide) _ _ _ h

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter.Exit
