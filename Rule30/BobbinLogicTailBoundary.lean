import Rule30.BobbinLogicTailSpindle

/-! A candidate interface at the head and rear of the five-phase FIFO.
The additional transition emits a short string of low commands on the
tenth consecutive low. It is an explicit extension of the source.
No ordinary Rule 30 realization of this transition is assumed here. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

abbrev PC := Fin 9
def delta (i : PC) : Digit := [0,2,0,4,0,1,0,1,2][i.val]!
def lows (d : Digit) : Word := List.replicate (10+d.val) false

structure Control where
  pos : Digit
  age : Nat
  pc : PC
deriving Repr, DecidableEq

def rise (z : Nat) (b : Bool) := if b then 0 else min 10 (z+1)
def edge (z : Nat) (b : Bool) := !b && decide (z=9)
def advance (c : Control) (b : Bool) : Control :=
  ⟨c.pos+1,rise c.age b,if edge c.age b then c.pc+1 else c.pc⟩
def emit (c : Control) (b : Bool) : Word :=
  if b then birth c.pos else if edge c.age b then lows (delta c.pc) else []

def tick : Control × Word → Control × Word
  | (c,[]) => (c,[])
  | (c,b::w) => (advance c b,w++emit c b)

theorem bounded (x : Control × Word) (h : x.1.age≤10) : (tick x).1.age≤10 := by
  obtain ⟨c,_|⟨b,w⟩⟩ := x
  · exact h
  cases b <;> simp [tick,advance,rise] <;> omega

def run (x : Control × Word) : Nat → Control × Word
  | 0 => x
  | n+1 => run (tick x) n

def pass (c : Control) : Word → Control × Word
  | [] => (c,[])
  | b::w =>
    let u := pass (advance c b) w
    (u.1,emit c b++u.2)

theorem process (c : Control) (w u : Word) :
    run (c,w++u) w.length=((pass c w).1,u++(pass c w).2) := by
  induction w generalizing c u with
  | nil => simp [run,pass]
  | cons b w ih =>
    simp only [List.cons_append,List.length_cons,run,tick,List.append_assoc,pass]
    rw [ih,List.append_assoc]

theorem whole (c : Control) (w : Word) : run (c,w) w.length=pass c w := by
  simpa using process c w []

theorem pass.append (c : Control) (u v : Word) :
    pass c (u++v)=
      ((pass (pass c u).1 v).1,(pass c u).2++(pass (pass c u).1 v).2) := by
  induction u generalizing c with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append,pass,ih,List.append_assoc]

/-- The second component is true until the first insert request. -/
def test (z : Nat) : Word → Nat × Bool
  | [] => (z,true)
  | b::w =>
    let r := test (rise z b) w
    (r.1,!edge z b && r.2)

theorem test.append {z t r : Nat} {u v : Word}
    (a : test z u=(t,true)) (b : test t v=(r,true)) : test z (u++v)=(r,true) := by
  induction u generalizing z with
  | nil =>
    have := congrArg Prod.fst a
    change z=t at this
    exact this ▸ b
  | cons x u ih =>
    simp only [test,Prod.mk.injEq,Bool.and_eq_true] at a
    simp only [List.cons_append,test,ih (z:=rise z x) (Prod.ext a.1 a.2.2),a.2.1]
    rfl

theorem clean {z t : Nat} {w : Word} (h : test z w=(t,true)) (p : Digit) (i : PC) :
    pass ⟨p,z,i⟩ w=(⟨(scan p w).write,t,i⟩,children (scan p w).ones) := by
  induction w generalizing p z with
  | nil =>
    have e : z=t := congrArg Prod.fst h
    rw [e];rfl
  | cons b w ih =>
    simp only [test,Prod.mk.injEq,Bool.and_eq_true,Bool.not_eq_true] at h
    have low : edge z b=false := by simpa using h.2.1
    have a := ih (z:=rise z b) (Prod.ext h.1 h.2.2) (p+1)
    rw [pass,show advance ⟨p,z,i⟩ b=⟨p+1,rise z b,i⟩ by simp [advance,low],a,scan]
    cases b <;> simp [pre,children,emit,low]

def Quiet (w : Word) : Prop := ∃t,t<10 ∧ test 10 w=(t,true) ∧ test t w=(t,true)
def check (w : Word) : Bool :=
  let t := (test 10 w).1
  t<10 && (test 10 w).2 && test t w == (t,true)

theorem checked {w : Word} (h : check w=true) : Quiet w := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨_,h.1.1,Prod.ext rfl h.1.2,h.2⟩

theorem Quiet.repeat {w : Word} (h : Quiet w) {n : Nat} (hn : 0<n) :
    Quiet (copies w n) := by
  obtain ⟨t,u,a,b⟩ := h
  refine ⟨t,u,?_⟩
  induction n with
  | zero => contradiction
  | succ n ih =>
    cases n with
    | zero => simpa [copies] using And.intro a b
    | succ n =>
      obtain ⟨f,g⟩ := ih (by omega)
      rw [copies]
      exact ⟨test.append a g,test.append b g⟩

private theorem add (p : Digit) (n : Nat) : (p+1)+phase n=p+phase (n+1) := by
  rw [phase.add]
  exact (show ∀p q : Digit, (p+1)+q=p+(q+1) by decide) p _

theorem blank (p : Digit) (n : Nat) : scan p (List.replicate n false)=⟨p+phase n,[]⟩ := by
  induction n generalizing p with
  | zero => simp [scan,phase]
  | succ n ih => rw [List.replicate_succ,scan,ih,add];rfl

theorem close (p d : Digit) : scan p (lows d)=⟨p+d,[]⟩ := by
  rw [lows,blank,(show ∀k : Digit,phase (10+k.val)=k by decide) d]

private theorem tailPass (n z : Nat) (p : Digit) (i : PC) (a : z≤10) (b : 10≤z+n) :
    pass ⟨p,z,i⟩ (List.replicate n false)=
      (⟨p+phase n,10,if z<10 then i+1 else i⟩,if z<10 then lows (delta i) else []) := by
  induction n generalizing p z i with
  | zero =>
    have : z=10 := by omega
    simp [this,pass,phase]
  | succ n ih =>
    rw [List.replicate_succ,pass]
    have s := ih (min 10 (z+1)) (p+1) (if z=9 then i+1 else i) (by omega) (by omega)
    rw [show advance ⟨p,z,i⟩ false=⟨p+1,min 10 (z+1),if z=9 then i+1 else i⟩ by simp [advance,rise,edge]]
    rw [s,add]
    rcases Nat.lt_trichotomy z 9 with l|e|g
    · simp [emit,edge,show z≠9 by omega,show min 10 (z+1)<10 by omega,show z<10 by omega]
    · simp [e,emit,edge]
    · simp [show z=10 by omega,show min 10 11=10 by decide,emit,edge]

def Armed (w : Word) : Prop := ∃u d,Quiet u ∧ w=u++lows d

theorem release {w : Word} (h : Armed w) (p : Digit) (i : PC) :
    run (⟨p,10,i⟩,w) w.length=
      (⟨(scan p w).write,10,i+1⟩,children (scan p w).ones++lows (delta i)) := by
  obtain ⟨u,d,⟨t,l,e,_⟩,rfl⟩ := h
  rw [whole,pass.append,clean e,scan.append,close]
  have f := tailPass (10+d.val) t (scan p u).write i (by omega) (by omega)
  rw [(show ∀k : Digit,phase (10+k.val)=k by decide) d,if_pos l,if_pos l] at f
  change pass _ (lows d)=_ at f
  simp only [f,pre,List.append_nil]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary
