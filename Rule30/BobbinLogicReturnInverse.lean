import Rule30.BobbinLogicReturnCountdown

/-! If a countdown worked, the zero input would, on its own,
realize every negative power of a fixed phase action between the
original two flanks. This excludes every eventually repeating or
bounded run, including exhaustion. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Countdown
open Action (act below rep)
set_option Elab.async false

variable {f : Format} {h m n : Nat}

def residual (f : Format) (h m : Nat) := (turns (f.state 0) (h*m)).ones

theorem remove (w a b : Tape) : act w a=act w b ↔ a=b :=
  ⟨cancel,congrArg _⟩

/-- Equal output actions on one and two copies of a block determine
the output action on no copies. -/
theorem law {a b d l r u : Tape}
    (x : Same (a++d++b) (l++r)) (y : Same (a++(d++d)++b) (l++u++r)) (s t : Tape) :
    act (a++b) t=act (l++r) s ↔ act l t=act u (act l s) := by
  have e := x t
  have g := y s
  rw [Action.append,Action.append,Action.append] at e
  rw [Action.append,Action.append,Action.append,Action.append,Action.append] at g
  rw [Action.append,←x,Action.append,Action.append,remove,
      ←remove d,←remove b,e,g,remove]

theorem backward (c : Counts f h) (q : Quiet (rep f.u m) h) (s t : Tape) :
    act (residual f h m) t=act (f.word 0) s ↔
      act f.l t=act (rep f.u m) (act f.l s) := by
  obtain ⟨v,k,a,b,e,v0⟩ := common c q
  have z : turns (f.state 0) (h*m)=⟨f.p,below (f.word 0) v⟩ := by
    rw [←k]; exact Scale.closes v0
  have x := a.2
  have y := b.2
  rw [Nat.zero_add,Format.word,Format.word,rep,List.append_nil,
      Action.below.product,Action.below.product,Action.append,e] at x
  rw [Format.word,Format.word,Action.rep.add,
      Action.below.product,Action.below.product,Action.append,
      Action.below.product,Action.append,e,e] at y
  rw [residual,z,Format.word,rep,List.append_nil,Action.below.product]
  exact law x y s t

theorem surject (w s : Tape) : ∃t,act w t=s := by
  refine ⟨act (Action.inv s.length w) s,?_⟩
  rw [←Action.append]
  exact (Action.inverse w s _ rfl).2

/-- No two zero-input checkpoints can have equivalent actions,
even when their intermediate words have arbitrary lengths. -/
theorem distinct (c : Counts f h) (p : 0<Energy.mass f.u)
    (x : Quiet (rep f.u m) h) (y : Quiet (rep f.u (m+n)) h) (b : 0<n) :
    ¬Same (residual f h m) (residual f h (m+n)) := by
  intro e
  apply Nat.ne_of_gt p
  apply (Energy.finiteOrder f.u).mp
  refine ⟨n,b,fun s => ?_⟩
  obtain ⟨u,r⟩ := surject f.l s
  obtain ⟨v,t⟩ := surject f.l (act (rep f.u m) s)
  have k := backward c x u v
  rw [e,backward c y,r,t,show m+n=n+m by omega,Action.rep.add,
      Action.append,remove] at k
  exact (k.mpr rfl).symm

theorem noDrain (c : Counts f h) (p : 0<Energy.mass f.u) (l : 0<h) :
    ¬drains (f.state 0) := by
  rintro ⟨i,e⟩
  let b := 5^h*(i+1)
  have low : i+1≤b := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have mid := Nat.le_mul_of_pos_left b l
  have gone (m : Nat) (h' : i≤h*m) : residual f h m=[] := by
    obtain ⟨n,u⟩ := Nat.exists_eq_add_of_le h'
    rw [residual,u,turns.add]
    clear u h'
    induction n with
    | zero => exact e
    | succ n ih => rw [turns,turn,ih];rfl
  have v : Quiet (rep f.u (b+b)) h := by
    rw [show b+b=5^h*((i+1)+(i+1)) by rw [Nat.mul_add]]
    exact repeatQuiet _ _ _
  apply distinct c p (repeatQuiet f h (i+1)) v (by omega)
  rw [gone b (by omega),gone (b+b) (by rw [Nat.mul_add];omega)]
  exact Same.refl _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Countdown
