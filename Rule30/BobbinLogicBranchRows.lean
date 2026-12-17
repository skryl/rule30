import Rule30.BobbinLogicBranchCommutator

/-! A quiet row leaves the first cursor unchanged. Its five child
words compose coordinate by coordinate. A local change at one cursor
is required to act trivially on the other four. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
open Action (inv rep)
set_option Elab.async false

def sec (w : Tape) (i : Digit) := (send i w).ones

def Quiet (w : Tape) := ∀i,(send i w).write=i

def Abelian (R : Rel) := ∀a b,R (a++b) (b++a)

def Null (n : Nat) (w : Tape) :=
  ∀R : Rel,Valid (n+1) R → Abelian R → R w []

def Local (n : Nat) (R : Rel) (i : Digit) (a b : Tape) :=
  ∃w, Quiet w ∧ Null n w ∧ R (sec w i++a) b ∧ ∀j,j≠i → R (sec w j) []

variable {n : Nat} {R : Rel} {a b c d : Tape} {i : Digit}

theorem Quiet.empty : Quiet [] := fun _ => rfl

theorem Quiet.append (h : Quiet a) (e : Quiet b) : Quiet (a++b) := by
  intro j
  rw [send.append,pre,h]
  exact e _

theorem sec.append (h : Quiet a) (b : Tape) (j : Digit) :
    sec (a++b) j=sec a j++sec b j := by
  rw [sec,send.append,pre,h];rfl

theorem Quiet.rep (h : Quiet a) (k : Nat) : Quiet (Action.rep a k) := by
  induction k with
  | zero => exact empty
  | succ k ih => exact h.append ih

theorem Quiet.reverse (h : Quiet a) (n : Nat) : Quiet (inv n a) := h.rep _

theorem sec.rep (h : Quiet a) (k : Nat) (j : Digit) :
    sec (Action.rep a k) j=Action.rep (sec a j) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Action.rep,sec.append h,ih,Action.rep]

theorem sec.reverse (h : Quiet a) (n : Nat) (j : Digit) :
    sec (inv n a) j=inv n (sec a j) := sec.rep h _ _

theorem Quiet.comm (h : Quiet a) (e : Quiet b) (n : Nat) : Quiet (Branch.comm n a b) :=
  ((h.append e).append (h.reverse _)).append (e.reverse _)

theorem sec.comm (h : Quiet a) (e : Quiet b) (n : Nat) (j : Digit) :
    sec (Branch.comm n a b) j=Branch.comm n (sec a j) (sec b j) := by
  rw [Branch.comm,sec.append ((h.append e).append (h.reverse n)),
      sec.append (h.append e),sec.append h,sec.reverse h,sec.reverse e];rfl

def lever (d : Digit) := rep [3] d.val ++ [0] ++ rep [3] (5-d.val)

theorem lever.spec (d j : Digit) : send j (lever d)=⟨j,[j+d]⟩ := by
  decide +revert +kernel

def pull (i : Digit) : Tape → Tape
  | [] => []
  | r::w => lever (r-i) ++ pull i w

theorem lever.quiet (d : Digit) : Quiet (lever d) := fun j => by rw [spec]

theorem pull.quiet (i : Digit) (w : Tape) : Quiet (pull i w) := by
  induction w with
  | nil => exact Quiet.empty
  | cons r w ih => exact (lever.quiet _).append ih

theorem pull.atCursor (i : Digit) (w : Tape) : sec (pull i w) i=w := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    rw [pull,sec.append (lever.quiet _),ih,sec,lever.spec]
    rw [(show ∀a b : Digit,a+(b-a)=b by decide) i r];rfl

theorem Quiet.inverse (q : Quiet a) (n : Nat) : Same (n+1) (a++inv n a) [] := by
  intro s l
  match s with
  | [] => contradiction
  | j::s =>
    rw [Action.act,Action.none,(q.append (q.reverse n)) j]
    change j::Action.act (sec (a++inv n a) j) s=_
    rw [sec.append q,sec.reverse q,(Action.inverse _ _ n (by simpa using l)).1]

theorem Null.empty (n : Nat) : Null n [] := fun _ h _ => h.refl _

theorem Null.append (x : Null n a) (y : Null n b) : Null n (a++b) :=
  fun _ h p => h.both (x _ h p) (y _ h p)

theorem Null.reverse (x : Null n a) (q : Quiet a) : Null n (inv n a) := by
  intro R h p
  exact h.trans (h.sym (h.right (x R h p) _)) (h.extendsSame (q.inverse n))

theorem Null.surround (x : Null n a) (q : Quiet b) : Null n (b++a++inv n b) := by
  intro R h p
  exact h.trans (h.right (h.trim (x R h p) b) _) (h.extendsSame (q.inverse n))

theorem Null.comm (q : Quiet a) (e : Quiet b) (n : Nat) : Null n (Branch.comm n a b) := by
  intro R h p
  have f := h.right (h.left a (p b (inv n a))) (inv n b)
  have g := h.both (h.extendsSame (q.inverse n)) (h.extendsSame (e.inverse n))
  simp only [List.append_assoc] at f g
  simpa only [Branch.comm,List.append_assoc] using h.trans f g

theorem localValid (h : Valid n R) (i : Digit) : Valid n (Local n R i) where
  extendsSame p := ⟨[],Quiet.empty,Null.empty _,h.extendsSame p,fun _ _ => h.refl _⟩
  sym {u v} p := by
    obtain ⟨w,q,nw,e,z⟩ := p
    refine ⟨inv n w,q.reverse _,nw.reverse q,?_,?_⟩
    · rw [sec.reverse q]
      refine h.trans (h.left _ (h.sym e)) ?_
      simpa only [List.append_assoc,List.nil_append] using h.right (h.remove (sec w i)) u
    intro j ne
    rw [sec.reverse q]
    exact h.unique (by rw [List.append_nil];exact z j ne)
  trans {u v x} p g := by
    obtain ⟨w,q,nw,e,z⟩ := p
    obtain ⟨y,d,ny,f,b⟩ := g
    refine ⟨y++w,d.append q,ny.append nw,?_,?_⟩
    · rw [sec.append d,List.append_assoc]
      exact h.trans (h.left _ e) f
    intro j ne
    rw [sec.append d]
    exact h.both (b j ne) (z j ne)
  both {u v x y} p g := by
    obtain ⟨w,q,nw,e,z⟩ := p
    obtain ⟨t,d,nt,f,b⟩ := g
    have a := pull.quiet i v
    refine ⟨pull i v++t++inv n (pull i v)++w,((a.append d).append (a.reverse _)).append q,
      (nt.surround a).append nw,?_,?_⟩
    · rw [sec.append ((a.append d).append (a.reverse _)),sec.append (a.append d),sec.append a,
        sec.reverse a,pull.atCursor]
      simp only [List.append_assoc]
      have k : R (sec w i++(u++x)) (v++x) := by
        simpa only [List.append_assoc] using h.right e x
      refine h.trans (h.left v (h.left _ (h.left _ k))) ?_
      have l : R (inv n v++(v++x)) x := by
        simpa only [List.append_assoc,List.nil_append] using h.right (h.remove v) x
      exact h.left v (h.trans (h.left _ l) f)
    intro j ne
    rw [sec.append ((a.append d).append (a.reverse _)),sec.append (a.append d),sec.append a,
        sec.reverse a]
    have l := h.trim (b j ne) (sec (pull i v) j)
    exact h.both (h.trans (h.right l _) (h.erase _)) (z j ne)

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
