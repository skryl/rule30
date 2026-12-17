import Rule30.ForwardLoomBobbinProgram

/-! A repeated block can be invisible to all the write positions of
a bounded number of actual five-rule sweeps. Two such blocks then
have independent descendants, even with controllers at both ends. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block
open Action (act below rep history)
set_option Elab.async false

theorem history_size (s : State) (k : Nat) :
    (history s k).length=k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [history,List.length_cons,ih]

/-- Equality of the phase actions gives equality of the autonomous
phases. The descendants can still depend on the particular word. -/
theorem follows (p : Digit) (w v : Tape) (k : Nat)
    (e : ∀s : Tape,s.length=k → act w s=act v s) :
    turns ⟨p,w⟩ k=⟨(turns ⟨p,v⟩ k).write,below w (history ⟨p,v⟩ k)⟩ := by
  induction k generalizing p w v with
  | zero => rfl
  | succ k ih =>
    have h (x : Tape) (l : x.length=k) :
        (send p w).write=(send p v).write ∧
          act (send p w).ones x=act (send p v).ones x := by
      have a := e (p::x) (by rw [List.length_cons,l])
      rwa [act,act,List.cons.injEq] at a
    have f := (h (List.replicate k 0) (List.length_replicate ..)).1
    rw [history,below,Nat.add_comm k 1,turns.add,turns.add]
    change turns (send p w) k=⟨(turns (send p v) k).write,below (send p w).ones
      (history (send p v) k)⟩
    have g : send p w=⟨(send p v).write,(send p w).ones⟩ :=
      congrArg (fun q => State.mk q (send p w).ones) f
    exact (congrArg (fun s => turns s k) g).trans (ih _ _ _ (fun x l => (h x l).2))

theorem invisible (w s : Tape) (h : Nat) (l : s.length≤h) :
    act (rep w (5^h)) s=s := by
  have a := Action.order w (s++List.replicate (h-s.length) 0) h
    (by rw [List.length_append,List.length_replicate]; omega)
  rw [Action.extend] at a
  exact List.append_inj_left a (Action.length ..)

/-- The same two functions work for every pair of independent
arguments. Even the final write phase is independent of the pair. -/
theorem separate (p : Digit) (a b : Tape) {k h : Nat} (l : k≤h) :
    ∃q : Digit, ∃f g : Tape → Tape, ∀u v,
      turns ⟨p,a++rep u (5^h)++rep v (5^h)++b⟩ k=⟨q,f u++g v⟩ := by
  let xs := history ⟨p,a++b⟩ k
  let ys := act a xs
  have z : ys.length≤h := by rw [show ys=act a xs from rfl,Action.length,history_size]; exact l
  refine ⟨(turns ⟨p,a++b⟩ k).write,fun u => below a xs++below (rep u (5^h)) ys,
    fun v => below (rep v (5^h)) ys++below b ys,?_⟩
  intro u v
  have e (s : Tape) (d : s.length=k) :
      act (a++rep u (5^h)++rep v (5^h)++b) s=act (a++b) s := by
    have r : (act a s).length≤h := by rw [Action.length,d]; exact l
    rw [Action.append,Action.append,Action.append,invisible _ _ _ r,
      invisible _ _ _ r,Action.append]
  rw [follows _ _ _ _ e]
  simp only [Action.below.product,Action.append,←show xs=history ⟨p,a++b⟩ k from rfl,
    ←show ys=act a xs from rfl,invisible _ _ _ z,List.append_assoc]

end Rule30.ForwardLoom.Bobbin.Fifo.Block
