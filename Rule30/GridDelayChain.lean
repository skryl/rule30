import Rule30.GridDelayInstruction

/-!
Two instructions act on one pair and the first result immediately
selects a controlled write on a third tape bit. All latencies below
are relative to the pulse. There is no read or decision between the
operations on the physical row.
-/
namespace Rule30.Grid.DelayWord.Instruction
open Ruler (frame)
open Supply (row time)

def bit (a b : Bool) := 2*a.toNat+b.toNat

theorem nonzero (y : Row) :
    decide (low y≠0)=(y (-5) || y (-4)) := by
  exact (show ∀ a b,decide (bit a b≠0)=(a || b) by decide) _ _

theorem low_step (y : Row) (h : y (-2)=false) :
    low (frame y 1)=second (low y) (command y) := by
  have d : ∀ a b c,bit (a ^^ (b || c)) (b ^^ (c || false))=second (bit a b) c := by
    decide
  rw [low,show (1:Nat)=0+1 by rfl,HiddenTile.advance,HiddenTile.advance,Ruler.origin,
    show (-5:Int)+1= -4 by omega,show (-5:Int)+2= -3 by omega,
    show (-4:Int)+1= -3 by omega,show (-4:Int)+2= -2 by omega,h]
  exact d _ _ _

theorem upper_step (y : Row) :
    high (frame y 1)=(high y ^^ (flag y || y (-5))) ∧
    flag (frame y 1)=(flag y ^^ decide (low y≠0)) ∧
    extra (frame y 1)=(extra y ^^ (high y || flag y)) := by
  rw [nonzero]
  exact ⟨rfl,rfl,rfl⟩

theorem installed {y : Row} (h : Valid y) (b : Bool) :
    Valid (replace y (-3) b) ∧
    low (replace y (-3) b)=low y ∧ high (replace y (-3) b)=high y ∧
    extra (replace y (-3) b)=extra y ∧ command (replace y (-3) b)=b :=
  ⟨h,rfl,rfl,rfl,rfl⟩

theorem controls {y : Row} (h : Valid y) :
    low (frame y 1)=second (low y) (command y) ∧
    high (frame y 1)=(high y ^^ flag y) ∧ flag (frame y 1)=false ∧
    extra (frame y 1)=(extra y ^^ decide (Running.raw y≠0)) := by
  obtain ⟨a,b,c⟩ := upper_step y
  have p := h.1
  have z := p.trans (nonzero y)
  rw [p,Bool.xor_self] at b
  rw [z,Bool.or_assoc,Bool.or_comm (y (-4)),←Bool.or_assoc,Bool.or_self] at a
  rw [z] at c
  have q : ∀ a b d : Bool, (a || (b || d))=
      decide (4*a.toNat+2*b.toNat+d.toNat≠0) := by decide
  rw [show flag y=(y (-5)||y (-4)) from z]
  exact ⟨low_step y h.2,a,b,c.trans (congrArg _ (q ..))⟩

theorem action {y : Row} (h : Valid y) :
    let v := frame y 1
    let w := frame y 2
    let z := frame y 3
    high w=(high v ^^ v (-5)) ∧ flag w=decide (low v≠0) ∧
    extra w=(extra y ^^ (high y && flag y)) ∧
    extra z=(extra w ^^ (high v || decide (low v≠0))) := by
  let v := frame y 1
  let w := frame y 2
  obtain ⟨_,b,c,_⟩ := controls h
  have d : flag v=false := c
  have a : high v=(high y ^^ flag y) := b
  have f : extra v=(extra y ^^ (high y || flag y)) := (upper_step y).2.2
  obtain ⟨g,j,k⟩ := upper_step v
  rw [d,Bool.false_or] at g
  rw [d,Bool.false_xor] at j
  rw [d,Bool.or_false,a,f] at k
  have u := (upper_step w).2.2
  change high w=_ at g
  change flag w=_ at j
  rw [g,j,nonzero] at u
  rw [show ∀ b c d : Bool,((b ^^ c) || (c || d))=(b || (c || d)) by decide] at u
  dsimp only
  refine ⟨g,j,k.trans ?_,?_⟩
  · exact (show ∀ b c d : Bool,((b ^^ (c || d)) ^^ (c ^^ d))=(b ^^ (c && d))
      by decide) _ _ _
  rw [nonzero]
  exact u

theorem two_choices (x u v : Word) (l : x.length=u.length) (k : Nat) (b c : Bool) :
    let y := applyBit (entered x u v k) (!b)
    let z := applyBit y c
    low y=first (input x u v k) b ∧ command y=b ∧
    low z=second (low y) c ∧
    extra (frame z 1)=(extra y ^^ (high y && decide (low y≠0))) := by
  let y := applyBit (entered x u v k) (!b)
  obtain ⟨h,d,_,f⟩ := choose x u v l k b
  obtain ⟨g,q,a,p,r⟩ := installed h c
  have s := (controls g).1
  rw [q,r] at s
  have z := (action g).2.2.1
  rw [p,a,g.1,q] at z
  exact ⟨d,f,s,z⟩

theorem run (x u v : Word) (l : x.length=u.length) (k : Nat) :
    let t := time x u v k
    let z := row x u v k 1
    let s := Drift.direction v
    let y := frame z (t+3)
    let p := frame z (t+4)
    let q := frame z (t+5)
    command (frame z (t+2))=(!s) ∧ command y=s ∧
    low y=first (Running.raw (frame z t)) s ∧ low p=second (low y) s ∧
    flag y=decide (low y≠0) ∧ flag p=false ∧
    extra p=(extra y ^^ decide (Running.raw y≠0)) ∧
    extra q=(extra y ^^ (high y && flag y)) ∧ high q=(high p ^^ p (-5)) ∧
    extra (frame z (t+6))=(extra q ^^ (high p || decide (low p≠0))) := by
  obtain ⟨h,b,_,f⟩ := first_action x u v l k
  have d := controls h
  rw [f] at d
  obtain ⟨a,_,w,c⟩ := action h
  unfold middle at d a w c
  rw [←Ruler.add] at d
  rw [←Ruler.add,←Ruler.add] at a
  rw [←Ruler.add] at w
  rw [←Ruler.add,←Ruler.add,←Ruler.add] at c
  dsimp only
  rw [(Running.result x u v l k).1]
  exact ⟨code_bit x u v l k,f,b,d.1,h.1,d.2.2.1,d.2.2.2,w,a,c⟩

end Rule30.Grid.DelayWord.Instruction
