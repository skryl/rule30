import Rule30.ForwardProgram

/-!
A generated command cell at offset 14 selects NOR or OR of the two
literal input cells. The selected result overwrites the second input
at sample two. Sample six sends this result, a second result and a
fresh command to the next packet. Both choices release the same
unconsumed stock.
-/
namespace Rule30.Twin.Dual.Bank.Gate
open RingScan

def command (s : Pair) := !(s.a && s.b)

def decideBit (s : Pair) (c : Bool) :=
  if c then (s.a || s.b) else !(s.a || s.b)

def result (s : Pair) (c : Bool) : Pair :=
  ⟨decideBit s c,decideBit s c ^^ s.b⟩

def internal (s : Pair) (c : Bool) : Pair := ⟨(result s c).b,s.b⟩

def header (s : Pair) (c : Bool) := replace (label s) 14 c

theorem controlled (s : Pair) (c : Bool) : rotate (internal s c)=result s c := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem computed (s : Pair) : result s (command s)=rotate s := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem switch (s : Pair) : label s 14=command s := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem default_header (s : Pair) : header s (command s)=label s := by
  funext j
  rw [header,replace]
  split
  · subst j;exact (switch s).symm
  rfl

theorem literal (s : Pair) (c : Bool) :
    ports (header s c) 0=s ∧ header s c 14=c := by
  rw [ports,header,replace,replace,replace,if_neg (by decide),if_neg (by decide),if_pos rfl]
  exact ⟨read_label s,rfl⟩

set_option maxHeartbeats 3000000 in
theorem selected (q : Triple) (s : Pair) (c : Bool) :
    let w := Loop.walks q (header s c)
    w 40=current (internal s c) ∧
    (w 31).y.bit=(!(result s c).b) ∧ (w 32).y.bit=false ∧
    (w 33).y.bit=(result s c).a ∧ (w 35).y.bit=(result s c).b := by
  rcases q with ⟨x,y,z⟩
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> cases c <;>
    cases x <;> cases y <;> cases z <;> decide +kernel

structure Ready (x : Tape) (i : Nat) (s : Pair) (c : Bool) : Prop where
  head : ∀ j<40,x (i+j)=header s c j
  stock : Loop.drop x (i+40)=stream stockProgram

variable {x : Tape} {i : Nat} {s : Pair} {c : Bool}

theorem Ready.recode (e : Ready x i s c) (b : Bool) :
    Ready (replace x (i+14) b) i s b := by
  refine ⟨fun j h => ?_,?_⟩
  · rw [replace,e.head _ h,header,header,replace,replace]
    by_cases a : j=14
    · subst j;simp
    rw [if_neg (by omega),if_neg a,if_neg a]
  funext j
  rw [Loop.drop,replace,if_neg (by omega)]
  exact congrFun e.stock j

theorem Ready.read (e : Ready x i s c) : ports x i=s ∧ x (i+14)=c := by
  rw [ports,e.head _ (by decide),e.head _ (by decide),e.head _ (by decide)]
  exact literal _ _

theorem Ready.intermediate (e : Ready x i s c) :
    let y := passes x 2
    y (i+30)=(!(result s c).b) ∧ y (i+31)=false ∧
    y (i+32)=(result s c).a ∧ y (i+34)=(result s c).b := by
  have a (j : Nat) (h : j<40) :
      passes x 2 (i+j)=(Loop.walks (track x i) (header s c) (j+1)).y.bit := by
    rw [Loop.previous_bit,Nat.add_assoc]
    exact congrArg (fun t => t.y.bit)
      (Loop.movement x (header s c) i (j+1) (track x i) rfl (fun k hk => e.head k (by omega)))
  dsimp only
  rw [a _ (by decide),a _ (by decide),a _ (by decide),a _ (by decide)]
  exact (selected _ _ _).2

theorem Ready.transfer (e : Ready x i s c) :
    Ready (passes x 6) (i+70) (result s c) (command (result s c)) := by
  have t : track x (i+40)=current (internal s c) :=
    (Loop.movement _ _ _ _ _ rfl e.head).trans (selected _ _ _).1
  have z : Loop.drop x (i+40)=attach (compile rotate) (stream stockProgram) :=
    e.stock.trans (expansion stockProgram)
  have u := prefix_put z
  have a := reads t u
  have p : track (passes x 3) (i+70)=next (result s c) := by
    rw [show i+70=i+40+30 by omega]
    have h := (Loop.movement _ _ _ _ _ rfl a).trans (Pack.word_step _ _ _).2
    rw [action,controlled] at h
    exact h
  have b : Loop.drop (passes x 3) (i+70)=hand (stream stockProgram) := by
    rw [show i+70=i+40+30 by omega]
    exact Loop.preserved ((Loop.movement _ _ _ _ _ t u).trans
      (Pack.word_step _ _ empty).1) (suffix_put z)
  have w := prefix_put b
  rw [show (6:Nat)=3+3 by decide,passes_add]
  refine ⟨?_,restore ((Loop.movement _ _ _ _ _ p w).trans (release _)) (suffix_put b)⟩
  rw [default_header]
  exact fun j h => (reads p w j h).trans (emission _ ⟨j,h⟩)

end Rule30.Twin.Dual.Bank.Gate
