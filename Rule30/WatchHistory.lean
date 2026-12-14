import Rule30.WatchScan

/-!
Clearing the accumulator preserves the complete instruction history
in the growing right suffix. In particular, the right word alone,
with the number of instructions, determines all previous commands.
-/
namespace Rule30.Watched.Control.Store

def feed : List Bool → Nat → Nat
  | [],x => x
  | c::cs,x => feed cs (tick c x)

theorem append (u v : List Bool) (x : Nat) :
    feed (u++v) x=feed v (feed u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons c u ih => rw [List.cons_append,feed,feed,ih]

theorem opcode (p x : Nat) : feed (op p) x=act p x := by
  have a (y : Nat) : feed (List.replicate p true) y=high p y := by
    induction p generalizing y with
    | zero => rfl
    | succ p ih => rw [List.replicate_succ,feed,ih,high]
  exact a _

theorem sequence (p : Nat) (ps : List Nat) (x : Nat) :
    feed (plan (p::ps)) x=feed (plan ps) (act p x) := by
  rw [plan,List.flatMap_cons,append,opcode];rfl

theorem regular {y : Nat} (h : Locked y) (m : Nat) :
    feed (plan (List.replicate m 3)) (y <<< 1)=word y m <<< 1 := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    have p : act 3 (y <<< 1)=next y <<< 1 :=
      (low ((contact y).trans h.stable.2.1)).symm
    rw [List.replicate_succ,sequence,p]
    exact ih h.stable.2.2.1

theorem renewed (n x : Nat) :
    (act 3 (high (n+54) x)).testBit 0=false := by
  rw [high_add]
  have p := (safe_exit (high n x)).2
  have a : ∀ i∈A, i.testBit 0=false := by decide +kernel
  exact (initial _ 13 0 (by decide)).trans (a _ p)

theorem single {w : Nat} (h : Locked w) (o : Instruction) :
    feed (plan (packet o)) (w <<< 1)=update o w <<< 1 := by
  let x := tick false (w <<< 1)
  cases o with
  | clear =>
    rw [packet,sequence,sequence]
    exact (low (renewed 41 x)).symm
  | test =>
    rw [packet,sequence,sequence,sequence]
    exact (low (renewed 40 (tick false x))).symm
  | nand b =>
    cases b with
    | true => exact regular h _
    | false =>
      rw [packet,sequence,sequence]
      have p := (clear_word [] x 37).1.lock
      let z := act 3 (high 91 x)
      have e : z >>> 1 <<< 1=z := low (renewed 37 x)
      change feed (plan [3]) z=next (z >>> 1) <<< 1
      exact (congrArg (feed (plan [3])) e.symm).trans (regular p 1)

theorem trace {w : Nat} {q : Bool} (ops : List Instruction) (h : Held w q) (r : runs ops q) :
    feed (plan (assemble ops)) (w <<< 1)=memory ops w <<< 1 := by
  induction ops generalizing w q with
  | nil => rfl
  | cons o ops ih =>
    rw [runs] at r
    have a := (apply_instruction o [] h r.1).1
    rw [assemble,List.flatMap_cons,plan,List.flatMap_append,append]
    change feed (plan (assemble ops)) (feed (plan (packet o)) (w <<< 1))=_
    rw [single h.lock]
    exact ih a r.2

theorem trace_length (ops : List Instruction) : (plan (assemble ops)).length=100*ops.length := by
  simpa [train] using duration ops []

theorem growing {w n : Nat} {q : Bool} (ops : List Instruction)
    (h : Held w q) (r : runs ops q) (e : Top w n) :
    Top (memory ops w) (n+100*ops.length) := by
  have g (u : List Bool) {x j : Nat} (a : Top x j) : Top (feed u x) (j+u.length) := by
    induction u generalizing x j with
    | nil => exact a
    | cons c u ih =>
      rw [feed,List.length_cons,show j+(u.length+1)=j+1+u.length by omega]
      exact ih (a.tick c)
  have p := g (plan (assemble ops)) e.pad
  rw [trace ops h r,trace_length,show n+1+100*ops.length=n+100*ops.length+1 by omega] at p
  have a := p.drop
  rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel _ (by decide)] at a
  exact a

theorem unique {u v : List Bool} {x y : Nat} (n : u.length=v.length)
    (e : feed u x=feed v y) : u=v ∧ x=y := by
  induction u generalizing x y v with
  | nil =>
    have p : v=[] := List.eq_nil_of_length_eq_zero n.symm
    rw [p] at e ⊢
    exact ⟨rfl,e⟩
  | cons c u ih =>
    cases v with
    | nil => simp at n
    | cons d v =>
      have l : u.length=v.length := by simpa using n
      rw [feed,feed] at e
      obtain ⟨rfl,s⟩ := ih l e
      have r : x=y := by
        let b := x.log2+y.log2+1
        have a : Short x b := fun i hi => short x i (by unfold b at hi;omega)
        have f : Short y b := fun i hi => short y i (by unfold b at hi;omega)
        exact (peel_sound (y:=tick c x) (c:=c) (fun _ => rfl) a).symm.trans
          ((congrArg (fun z => peel z b) s).trans (peel_sound (c:=d) (fun _ => rfl) f))
      subst y
      have p := congrArg (fun z => z.testBit 0) s
      simp only [tick_zero,localRule] at p
      have eq : c=d := by
        exact (show ∀ a b u : Bool, (a ^^ u)=(b ^^ u) → a=b by decide) c d _ p
      exact ⟨by rw [eq],rfl⟩

private theorem single_length (o : Instruction) : (plan (packet o)).length=100 := by
  cases o with
  | nand b => cases b <;> decide +kernel
  | _ => decide +kernel

private theorem different {o p : Instruction} (h : plan (packet o)=plan (packet p)) : o=p := by
  have t : ∀ o p : Instruction, plan (packet o)=plan (packet p) → o=p := by
    intro a b
    have forms (x : Instruction) : x=.nand false ∨ x=.nand true ∨ x=.test ∨ x=.clear := by
      cases x with
      | nand v => cases v <;> decide
      | _ => decide
    rcases forms a with rfl|rfl|rfl|rfl <;> rcases forms b with rfl|rfl|rfl|rfl <;> decide +kernel
  exact t _ _ h

private theorem unambiguous {ops ps : List Instruction} (k : ops.length=ps.length)
    (h : plan (assemble ops)=plan (assemble ps)) : ops=ps := by
  induction ops generalizing ps with
  | nil =>
    exact (List.eq_nil_of_length_eq_zero k.symm).symm
  | cons o ops ih =>
    cases ps with
    | nil => simp at k
    | cons p ps =>
      have j (a : Instruction) (b : List Instruction) :
          plan (assemble (a::b))=plan (packet a)++plan (assemble b) := by
        simp [plan,assemble]
      rw [j,j] at h
      have u (a : Instruction) (b : List Bool) :
          (plan (packet a)++b).take 100=plan (packet a) := by
        simpa only [single_length] using List.take_left (l₁:=plan (packet a)) (l₂:=b)
      have e := congrArg (List.take 100) h
      rw [u,u] at e
      have eq := different e
      subst p
      exact congrArg (List.cons o) (ih (by simpa using k) (List.append_cancel_left h))

theorem recover {w z : Nat} {q p : Bool} {ops ps : List Instruction}
    (h : Held w q) (f : Held z p) (r : runs ops q) (s : runs ps p)
    (k : ops.length=ps.length) (e : memory ops w=memory ps z) : ops=ps ∧ w=z := by
  have l : (plan (assemble ops)).length=(plan (assemble ps)).length := by
    rw [trace_length,trace_length,k]
  obtain ⟨a,b⟩ := unique (x:=w <<< 1) (y:=z <<< 1) l (by rw [trace _ h r,trace _ f s,e])
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq] at b
  exact ⟨unambiguous k a,by omega⟩

end Rule30.Watched.Control.Store
