import Rule30.DoubleRelayBobbinScriptProgram

/-! Positive script paths. A row can be skipped regardless of either
counter. The chosen destination is counted back into Z before rewind. -/
namespace Rule30.DoubleRelay.Bobbin.Script
set_option Elab.async false

def Travel (bs : Tape) (s v : Config PC) :=
  ∃ k, 0<k ∧ iterateSource (step program bs) s k=v

theorem append (bs : Tape) (s : Config PC) (k j : Nat) :
    iterateSource (step program bs) s (k+j) =
      iterateSource (step program bs) (iterateSource (step program bs) s k) j := by
  induction k generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ k ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem Travel.trans {bs : Tape} {s v t : Config PC}
    (a : Travel bs s v) (b : Travel bs v t) : Travel bs s t := by
  obtain ⟨i,l,h⟩ := a
  obtain ⟨j,r,g⟩ := b
  exact ⟨i+j,by omega,by rw [append,h,g]⟩

theorem skip (q r : PC) (h : program q=.read r q) (bs : Tape) (x y z n : Nat) (t : Tape) :
    Travel bs ⟨q,x,y,z,field n t⟩ ⟨r,x,y,z,t⟩ := by
  induction n with
  | zero => exact ⟨1,by decide,by simp [iterateSource,step,h,field]⟩
  | succ n ih =>
    have a : Travel bs ⟨q,x,y,z,field (n+1) t⟩ ⟨q,x,y,z,field n t⟩ :=
      ⟨1,by decide,by simp [iterateSource,step,h,field]⟩
    exact a.trans ih

theorem skipRow (bs : Tape) (x y z op a b : Nat) (t : Tape) :
    Travel bs ⟨.seek,x,y,z+1,row op a b t⟩ ⟨.seek,x,y,z,t⟩ := by
  have u : Travel bs ⟨.seek,x,y,z+1,row op a b t⟩ ⟨.skipOp,x,y,z,row op a b t⟩ :=
    ⟨1,by decide,rfl⟩
  have g := (skip .skipOp .skipYes rfl bs x y z op (field a (field b t))).trans
    ((skip .skipYes .skipNo rfl bs x y z a _).trans (skip .skipNo .seek rfl bs x y z b t))
  exact u.trans g

theorem destination (bs : Tape) (x y z a : Nat) (t : Tape) :
    Travel bs ⟨.target,x,y,z,field a t⟩ ⟨.seek,x,y,z+a,bs⟩ := by
  induction a generalizing z with
  | zero => exact ⟨2,by decide,rfl⟩
  | succ a ih =>
    have h : Travel bs ⟨.target,x,y,z,field (a+1) t⟩ ⟨.target,x,y,z+1,field a t⟩ :=
      ⟨2,by decide,rfl⟩
    rw [show z+(a+1)=z+1+a by omega]
    exact h.trans (ih (z+1))

theorem branch (bs : Tape) (x y a : Nat) (t : Tape) :
    Travel bs ⟨.target,x,y,0,field a t⟩ ⟨.seek,x,y,a,bs⟩ := by
  simpa only [Nat.zero_add] using destination bs x y 0 a t

theorem discard (bs : Tape) (x y a b : Nat) (t : Tape) :
    Travel bs ⟨.discard,x,y,0,field a (field b t)⟩ ⟨.seek,x,y,b,bs⟩ :=
  (skip .discard .target rfl bs x y 0 a _).trans (branch bs x y b t)

variable {m : Nat}

theorem skipInstruction (bs : Tape) (x y z : Nat) (cmd : Two.Instr (Fin m)) (t : Tape) :
    Travel bs ⟨.seek,x,y,z+1,emit cmd t⟩ ⟨.seek,x,y,z,t⟩ := by
  cases cmd <;> apply skipRow

theorem locate (bs : Tape) (x y z : Nat) (w : List (Two.Instr (Fin m)))
    (a : Two.Instr (Fin m)) (h : w[z]?=some a) :
    ∃ t,Travel bs ⟨.seek,x,y,z,w.foldr emit []⟩ ⟨.op0,x,y,0,emit a t⟩ := by
  induction w generalizing z with
  | nil => simp at h
  | cons c cs ih =>
    cases z with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst a
      exact ⟨cs.foldr emit [],1,by decide,rfl⟩
    | succ z =>
      obtain ⟨t,g⟩ := ih z (by simpa using h)
      exact ⟨t,(skipInstruction bs x y z c _).trans g⟩

theorem fetch (p : Table m) (s : State m) :
    ∃ t,Travel (tape p) (initial p s) ⟨.op0,s.x,s.y,0,emit (p s.pc) t⟩ :=
  locate (tape p) s.x s.y s.pc.val (List.ofFn p) (p s.pc) (by
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn];exact s.pc.isLt),
      List.getElem_ofFn])

end Rule30.DoubleRelay.Bobbin.Script
