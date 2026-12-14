import Rule30.ForwardReachRoot

/-!
All four logical records can be set independently during preparation
of a finite seed. The inverse below is only a compiler for the four
initial bits. The run uses ordinary, unmodified forward evolution.
-/
namespace Rule30.ForwardReach
open RingScan ForwardWall

def replace (x : Tape) (d : Nat) (v : Cells) : Tape := fun i =>
  if i=d+1 then v.a else if i=d+2 then v.b else if i=d+3 then v.c else
  if i=d+4 then v.d else x i

def realize (x : Tape) (d t : Nat) (v : Cells) : Tape := fun i =>
  if d<i ∧ i≤d+4 then passes (replace (steps x t) d v) t i else x i

def Plan.encode (s : Plan) (a b : Pair) : Cells :=
  ⟨if s.direct then a.left else a.right, if s.direct then a.right else a.left,
   if s.swap then b.right else b.left, if s.swap then b.left else b.right⟩

def install (x : Tape) (l : Link) (a b : Pair) :=
  realize x l.d l.write (l.schedule.encode (a.toggle (l.command x)) b)

structure Prepared (x : Tape) (l : Link) (q : Bool) (a b : Pair) : Prop where
  armed : Armed x l
  command : l.command x=q
  first : l.input (steps x l.load)=a
  second : l.output (steps x l.write)=b

variable {x y : Tape} {d t r n : Nat} {v : Cells} {l : Link}
  {q : Bool} {a b : Pair}

theorem replaced (x : Tape) (d : Nat) (v : Cells) :
    Through (replace x d v) x d ∧ cells (replace x d v) d=v := by
  constructor
  · intro i e
    simp [replace,show i≠d+1 by omega,show i≠d+2 by omega,
      show i≠d+3 by omega,show i≠d+4 by omega]
  simp [cells,replace]

theorem realized (x : Tape) (d t : Nat) (v : Cells) :
    cells (steps (realize x d t v) t) d=v := by
  let z := passes (replace (steps x t) d v) t
  have u : Through z x d := by
    apply backward (t:=t)
    rw [show steps z t=replace (steps x t) d v from cancel _ _]
    exact (replaced _ _ _).1
  have g : Through (realize x d t v) z (d+4) := by
    intro i h
    by_cases c : d<i
    · rw [realize,if_pos ⟨c,h⟩]
    rw [realize,if_neg (by omega)]
    exact (u i (by omega)).symm
  rw [cells_same (g.time t),show steps z t=replace (steps x t) d v from cancel _ _]
  exact (replaced _ _ _).2

theorem Plan.decode (s : Plan) (a b : Pair) :
    s.input (s.encode a b)=a ∧ s.output (s.encode a b)=b := by
  unfold input output encode
  cases s.direct <;> cases s.swap <;> exact ⟨rfl,rfl⟩

theorem Pair.cancel (p : Pair) (q : Bool) : (p.toggle q).toggle q=p := by
  cases q <;> simp [toggle]

theorem untouched (x : Tape) (l : Link) (a b : Pair) (i : Nat)
    (e : i≤l.d ∨ l.d+4<i) : install x l a b i=x i := by
  rw [install,realize,if_neg (by omega)]

theorem Armed.installed (g : Armed x l) (a b : Pair) :
    Prepared (install x l a b) l (l.command x) a b := by
  let z := install x l a b
  have s : Through z x l.d := fun i e => untouched x l a b i (.inl e)
  have h := g.copy s
  have c : l.command z=l.command x := s _ (by have := g.range;unfold Link.tap;omega)
  have p : cells (steps z l.write) l.d=l.schedule.encode (a.toggle (l.command x)) b :=
    realized _ _ _ _
  refine ⟨h,c,?_,?_⟩
  · have w := h.select
    rw [c,Link.input,p,(Plan.decode _ _ _).1] at w
    have u := congrArg (fun p : Pair => p.toggle (l.command x)) w
    dsimp only at u
    rw [Pair.cancel,Pair.cancel] at u
    exact u.symm
  · change l.output (steps z l.write)=b
    rw [Link.output,p]
    exact (Plan.decode _ _ _).2

theorem Prepared.copy (h : Prepared x l q a b) (s : Through y x (l.d+4)) :
    Prepared y l q a b := by
  refine ⟨h.armed.copy (s.short (by omega)),?_,?_,?_⟩
  · exact (s _ (by have := h.armed.range;unfold Link.tap;omega)).trans h.command
  · rw [Link.input,cells_same (s.time l.load)]
    exact h.first
  · rw [Link.output,cells_same (s.time l.write)]
    exact h.second

theorem Prepared.later (h : Prepared x l q a b) (u : l.d+4≤r) (n : Nat) :
    Prepared (base x r n) l q a b :=
  h.copy ((since x r (Nat.zero_le n)).short u)

theorem Prepared.run (h : Prepared x l q a b) :
    l.input (steps x l.write)=a.toggle q ∧
    l.output (steps x l.use)=b.toggle (!a.get q) := by
  rw [h.armed.use,h.armed.select,h.first,h.second,h.command,(a.write q).1]
  exact ⟨rfl,rfl⟩

end Rule30.ForwardReach
