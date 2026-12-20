import Rule30.BobbinLogicTailMirrorCarryRibbonScale

/-! The two multiplicities on a single 0/2 word are independent modulo
five. The three raw substitutions generate all 480 invertible linear
updates on this pair. No order or block structure of the input is needed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ribbon.Scale
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

abbrev Vec := Digit × Digit
def unit (b : Bool) : Vec := if b then (0,1) else (1,0)
def plus (x y : Vec) : Vec := (x.1+y.1,x.2+y.2)
def tally : Word → Vec
  | [] => (0,0)
  | b::w => plus (unit b) (tally w)

def move (o : Op) (x : Vec) : Vec :=
  match o with
  | .swap => (x.2,x.1)
  | .add => (x.1+x.2,x.2)
  | .mix => (2*x.1+2*x.2,2*x.1+x.2)

def applyAll : List Op → Vec → Vec
  | [],x => x
  | h::t,x => applyAll t (move h x)

theorem addAction (o : Op) (x y : Vec) :
    move o (plus x y)=plus (move o x) (move o y) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases o <;> decide +revert +kernel

theorem sumAction (p : List Op) (x y : Vec) :
    applyAll p (plus x y)=plus (applyAll p x) (applyAll p y) := by
  induction p generalizing x y with
  | nil => rfl
  | cons o p ih => rw [applyAll,addAction,ih];rfl

theorem letter (o : Op) (w : Word) :
    tally (w.flatMap (subst o))=move o (tally w) := by
  induction w with
  | nil => cases o <;> rfl
  | cons b w ih =>
    rw [List.flatMap_cons,tally]
    have x : ∀ (o : Op) (b : Bool) (w : Word),
        tally (subst o b++w)=plus (move o (unit b)) (tally w) := by
      intro i j v
      cases i <;> cases j <;> simp only [subst,List.cons_append,List.nil_append,tally]
      all_goals generalize tally v=z
      all_goals rcases z with ⟨a,c⟩
      all_goals decide +revert +kernel
    rw [x,ih,addAction]

theorem action (p : List Op) (w : Word) :
    tally (run p w)=applyAll p (tally w) := by
  induction p generalizing w with
  | nil => rfl
  | cons o p ih => rw [run,ih,letter,applyAll]

def diagonal (x : Digit) : List Op :=
  match x.val with
  | 2 => [.add,.swap,.mix,.swap,.add,.add,.swap,.add]
  | 3 => [.add,.swap,.add,.add,.add,.swap,.mix]
  | 4 => [.add,.swap,.add,.add,.add,.add,.swap,.add,.swap]
  | _ => []

def inv (d : Digit) : Digit := d*d*d
def factor (a b c d : Digit) : List Op :=
  let r := c*inv a
  let z := d-r*b
  let t := b*inv z
  diagonal a ++ [.swap] ++ diagonal z ++ [.swap] ++
    List.replicate t.val .add ++ [.swap] ++ List.replicate r.val .add ++ [.swap]

def compile (a b c d : Digit) :=
  if a=0 then factor c d a b ++ [.swap] else factor a b c d

theorem basis (a b c d : Digit) (h : a*d≠b*c) :
    applyAll (compile a b c d) (1,0)=(a,c) ∧
    applyAll (compile a b c d) (0,1)=(b,d) := by
  decide +revert +kernel

def lin (a b c d : Digit) (x : Vec) : Vec :=
  (a*x.1+b*x.2,c*x.1+d*x.2)

theorem row (a b : Digit) (bit : Bool) (x : Vec) :
    a*(plus (unit bit) x).1+b*(plus (unit bit) x).2=
      (if bit then b else a)+(a*x.1+b*x.2) := by
  rcases x with ⟨x,y⟩
  cases bit <;> decide +revert +kernel

theorem zero (v : List Op) : applyAll v (0,0)=(0,0) := by
  induction v with
  | nil => rfl
  | cons o v ih => rw [applyAll,show move o (0,0)=(0,0) by cases o <;> rfl,ih]

theorem matrix (a b c d : Digit) (h : a*d≠b*c) (w : Word) :
    tally (run (compile a b c d) w)=lin a b c d (tally w) := by
  rw [action]
  induction w with
  | nil =>
    rw [tally,zero]
    clear h
    decide +revert +kernel
  | cons k w ih =>
    rw [tally,sumAction,ih]
    have s : applyAll (compile a b c d) (unit k)=
        (if k then b else a,if k then d else c) := by
      cases k
      · exact (basis a b c d h).1
      exact (basis a b c d h).2
    rw [s,lin,lin,row,row]
    rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ribbon.Scale
