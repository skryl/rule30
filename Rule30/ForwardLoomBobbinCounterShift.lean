import Rule30.ForwardLoomBobbinCounterFacts

/-! Replacing a phase-two command changes the length emitted by
exactly five bits per added high. Nothing before that packet moves.
The unchanged suffix is still scanned at its original phase. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter
set_option Elab.async false
open HiddenTile.Ivy.Fifo (Word)
open Ring (tally)

def output (p : Digit) (w : Word) := children (scan p w).ones

theorem atPhase (p : Digit) (w : Word) :
    (scan p w).write=p+phase w.length := by
  have a : phase p.val=p := Fin.ext (Nat.mod_eq_of_lt p.isLt)
  have b := scan.write p.val w
  rw [a] at b
  rw [b,show phase (p.val+w.length)=phase p.val+phase w.length from
    Fin.ext (Nat.add_mod _ _ _),a]

theorem separate {p : Digit} {x : Word} (a : (scan p x).write=2) (b : Bool) (y : Word) :
    output p (x++b::y)=output p x ++ ((if b then X else [])++output 3 y) := by
  rw [output,scan.append,a,scan,pre,pre]
  change children ((scan p x).ones++((if b then [2] else [])++(scan 3 y).ones))=_
  rw [children,List.flatMap_append,List.flatMap_append]
  cases b <;> rfl

variable {w : Word} {p : Digit} {j d e : Nat} {b : Bool}

theorem edit (a : w[j]?=some b) (f : p+phase j=2) (v : Bool) :
    ∃x y : Word,x.length=tally p (w.take j) ∧
      output p w=x++((if b then X else [])++y) ∧
      output p (w.set j v)=x++((if v then X else [])++y) := by
  obtain ⟨r,l,_⟩ := Ring.mark a
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp a
  have g : (scan p (w.take j)).write=2 := by rw [atPhase,l,f]
  refine ⟨output p (w.take j),output 3 (w.drop (j+1)),rfl,?_,?_⟩
  · exact (congrArg (output p) r).trans (separate g _ _)
  rw [List.set_eq_take_append_cons_drop,if_pos lt,separate g]

theorem before (a : w[j]?=some b) (f : p+phase j=2) (v : Bool)
    (l : d<tally p (w.take j)) :
    (output p (w.set j v))[d]?=(output p w)[d]? := by
  obtain ⟨x,y,r,s,t⟩ := edit a f v
  rw [←r] at l
  rw [s,t,List.getElem?_append_left l,List.getElem?_append_left l]

theorem after (a : w[j]?=some b) (f : p+phase j=2) (v : Bool)
    (l : tally p (w.take j)+5*v.toNat≤d)
    (g : e+5*v.toNat=d+5*b.toNat) :
    (output p (w.set j v))[d]?=(output p w)[e]? := by
  obtain ⟨x,y,r,s,t⟩ := edit a f v
  have z (u : Bool) : ((if u then X else []) : Word).length=5*u.toNat := by cases u <;> rfl
  rw [s,t,←List.append_assoc,←List.append_assoc,
    List.getElem?_append_right (by rw [List.length_append,r,z];omega),
    List.getElem?_append_right (by rw [List.length_append,r,z];omega),
    List.length_append,List.length_append,z,z]
  congr 1
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter
