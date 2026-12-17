import Rule30.BobbinLogicMemoryClosure

/-! Arbitrary residual control words are allowed. Once the prefix
and release date are fixed there is a common continuation delay.
The initial switch bit selects between two arbitrary exact states. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Memory
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

theorem stepKey (p q : Digit) (b : Bool) (w : Tape) :
    send q (middle (select b (steer q p w)))=
      if b then (⟨1+p,up w⟩ : State) else ⟨p,w⟩ := by
  have k : send q (middle (steer q p w))=⟨p,w⟩ := Exact.unlock q ⟨p,w⟩
  cases b
  · exact k
  let z := middle (steer q p w)
  change send q (3::z)=⟨1+p,up w⟩
  rw [send.cons]
  change send (q+1) z=_
  rw [(show ∀d : Digit,d+1=1+d by decide) q]
  have f : (send (1+q) z).ones=up w := by
    rw [Suffix.translate,show send q z=_ from k];rfl
  have g : (send (1+q) z).write=1+p := by
    have v : (send q z).write=p := congrArg State.write k
    rw [Affine.endAt] at v ⊢
    exact (show ∀x y z : Digit,x+y=z → 1+x+y=1+z by decide) _ _ _ v
  exact (show ∀s : State,s.write=1+p → s.ones=up w → s=⟨1+p,up w⟩ from
    fun ⟨_,_⟩ a b => by simp only at a b;rw [←a,←b]) _ g f

theorem inject (v w : Tape) (p : Digit) (b : Bool) :
    turn ⟨3,v++middle (select b (steer (send 3 v).write p w))++[0,1]⟩=
      if b then inlet (1+p) (send 3 v).ones (up w) else inlet p (send 3 v).ones w := by
  have c (q : Digit) : send q [0,1]=⟨q,endcap q⟩ := by decide +revert
  rw [turn,List.append_assoc,send.append,send.append,stepKey]
  cases b <;> simp only [pre,inlet,c,Bool.false_eq_true,if_false,if_true,List.append_assoc]

variable {r v : Tape} {t : Nat}

theorem Armed.programmable (h : Armed r t 2 v) :
    ∃k,∀n,k≤n → ∀x y : State,∃u : Word,∀b,
      turns (state r t (select b u)) (t+2+n)=if b then y else x := by
  let a := (send 3 v).ones
  let p := 1-Branch.jump a
  have g : (send p a).write=1 := by
    rw [Affine.endAt]
    exact (show ∀i : Digit,1-i+i=1 by decide) _
  obtain ⟨k,f⟩ := compile p a g
  refine ⟨k,?_⟩
  intro n l x y
  obtain ⟨w,A,B⟩ := f n l x y
  refine ⟨steer (send 3 v).write p w,?_⟩
  intro b
  rw [turns.add,turns,h.release,inject]
  cases b
  · exact A
  exact B

def Switch (r : Tape) (t n : Nat) :=
  ∀x y : State,∃u : Word,∀b,
    let w := tape r t b u
    FirstLow w t ∧ read w (stamp w (t+2+n))=(if b then y else x) ∧
      ((∃j,line source w j=[]) ↔ drains (if b then y else x))

theorem switch (h : Armed r t 2 v) : ∃k,∀n,k≤n → Switch r t n := by
  obtain ⟨k,f⟩ := Armed.programmable h
  refine ⟨k,?_⟩
  intro n l x y
  obtain ⟨u,g⟩ := f n l x y
  refine ⟨u,?_⟩
  intro b
  dsimp only
  rw [Fifo.exact,Fifo.halt,install,g,Depth.drop _ (t+2+n),g]
  exact ⟨low h b u,rfl,Iff.rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Memory
