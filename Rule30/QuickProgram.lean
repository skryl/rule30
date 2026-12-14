import Rule30.QuickChain

/-!
One of sixteen two-input Boolean functions, followed by a NAND with
an independently stored third input. The first result and the third
operand occupy disjoint cells in the row at tick 64. The output at tick
72 is stored back into the actual register. Intermediate samples in
these layouts may also report.
-/
namespace Rule30.Quick.Program

/-- Bit a+2b gives the requested truth value. -/
def value (g : Fin 16) (a b : Bool) := g.val.testBit (a.toNat+2*b.toNat)

def base (g : Fin 16) : Nat :=
  match g.val with
  | 0 => 193347   | 1 => 17193643 | 2 => 77265391 | 3 => 27123683
  | 4 => 9517739  | 5 => 445739   | 6 => 1793067  | 7 => 1129131
  | 8 => 1105891  | 9 => 1957859  | 10 => 9494499 | 11 => 771855
  | 12 => 76046307 | 13 => 18546343 | 14 => 944143 | _ => 1539

def put (j : Nat) (b : Bool) := if b then 2^j else 0

def seed (g : Fin 16) (a b c : Bool) :=
  base g ||| put 21 a ||| put 22 b ||| put 4 c

def initial (g : Fin 16) (a b c : Bool) (w : Nat) := seed g a b c ||| (w <<< 69)

abbrev Loaded (x : Nat) (g : Fin 16) (a b c : Bool) := Agree x (seed g a b c) 69

theorem loaded (g : Fin 16) (a b c : Bool) (w : Nat) :
    Loaded (initial g a b c w) g a b c := Agree.of_or _ _ _

private theorem bit (j k : Nat) (b : Bool) :
    (put j b).testBit k=(decide (k=j) && b) := by
  cases b <;> simp [put,Nat.testBit_two_pow,eq_comm]

private theorem clear (g : Fin 16) :
    (base g).testBit 4=false ∧ (base g).testBit 21=false ∧
    (base g).testBit 22=false := by
  exact (show ∀ d : Fin 16, (base d).testBit 4=false ∧ (base d).testBit 21=false ∧
    (base d).testBit 22=false by decide) g

theorem apart (g : Fin 16) (a b c : Bool) (w : Nat) (i : Int) :
    row (initial g a b c w) i =
    if i=22 then a else if i=23 then b else if i=5 then c
    else row (initial g false false false w) i := by
  by_cases u : i≤0
  · simp [row,left _ _ u,show i≠22 by omega,show i≠23 by omega,show i≠5 by omega]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [row,right,right]
  obtain ⟨f,h,k⟩ := clear g
  have s : ∀ t, t<69 → (w <<< 69).testBit t=false := by
    intro t ht
    rw [Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬69≤t),Bool.false_and]
  by_cases v : j=21
  · subst j;simp [initial,seed,Nat.testBit_or,bit,s 21 (by decide),h]
  by_cases z : j=22
  · subst j;simp [initial,seed,Nat.testBit_or,bit,s 22 (by decide),k]
  by_cases p : j=4
  · subst j;simp [initial,seed,Nat.testBit_or,bit,s 4 (by decide),f]
  simp [initial,seed,Nat.testBit_or,bit,v,z,p,show 1+↑j≠(22:Int) by omega,
    show 1+↑j≠(23:Int) by omega,show 1+↑j≠(5:Int) by omega]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem finite : ∀ g : Fin 16, ∀ a b c : Bool,
    let x := seed g a b c
    Ready x ∧ enable (word x 8)=value g a b ∧ operand (word x 8)=c := by
  decide +kernel

variable {x : Nat} {g : Fin 16} {a b c : Bool}

private theorem window {y : Nat} (n : Nat) (h : Agree x y (5+8*n)) :
    Agree (word x n) (word y n) 5 := by
  suffices ∀ d k : Nat, Agree x y (k+8*d) → Agree (word x d) (word y d) k from this n 5 h
  intro d
  induction d with
  | zero => intro k u;exact u
  | succ d ih =>
    intro k p
    apply Agree.sweep (t:=8)
    exact ih _ (by rw [show k+8+8*d=k+8*(d+1) by omega];exact p)

theorem form (h : Loaded x g a b c) :
    Ready x ∧ enable (word x 8)=value g a b ∧ operand (word x 8)=c := by
  obtain ⟨r,e,f⟩ := finite g a b c
  have p := window 8 h
  refine ⟨h.ready (by decide) r,(p 0 (by decide)).trans e,?_⟩
  unfold operand
  rw [p 2 (by decide),p 3 (by decide),p 4 (by decide)];exact f

theorem staged (h : Loaded x g a b c) :
    let y := run (row x) 64
    y 1=value g a b ∧ y 2=value g a b ∧ (!y 3 && !y 4 && y 5)=c := by
  obtain ⟨r,u,v⟩ := form h
  rw [show 64=8*8 by rfl,r.round]
  exact ⟨u,(r.stable 8).1.trans u,v⟩

theorem output (h : Loaded x g a b c) :
    let z := run (row x) 72
    z 1=nand (value g a b) c ∧ z 2=nand (value g a b) c := by
  obtain ⟨r,u,v⟩ := form h
  obtain ⟨p,q,s⟩ := staged h
  obtain ⟨e,f⟩ := r.cascade 8
  change run (row x) 72 1=nand (run (row x) 64 1)
    (!run (row x) 64 3 && !run (row x) 64 4 && run (row x) 64 5) at e
  rw [p,s] at e
  exact ⟨e,f.trans e⟩

theorem readouts (h : Loaded x g a b c) :
    (alarm.fires (run (row x) 63) ↔ value g a b=false) ∧
    (alarm.fires (run (row x) 71) ↔ (value g a b && c)=true) := by
  obtain ⟨r,p,q⟩ := form h
  constructor
  · rw [alarm,show 63=8*7+7 by rfl,r.gates _ _ _ (by decide),show 7+1=8 by rfl,p]
    simp
  rw [r.readout,show 71/8=8 by rfl,done,mark,p,q]
  simp

theorem reuse (r : Ready x) (n : Nat) (h : Loaded (word x n) g a b c) :
    let z := run (row x) (8*n+72)
    z 1=nand (value g a b) c ∧ z 2=nand (value g a b) c := by
  rw [run_add,r.round]
  exact output h

end Rule30.Quick.Program
