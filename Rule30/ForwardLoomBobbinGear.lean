import Rule30.ForwardLoomBobbinScaleShort

/-! One recurring carrier. The four cuts use the phase at the start of
the current binary tape. A carrier shifts the starting phase backward
by one place in this list. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear
open HiddenTile.Ivy.Fifo (Word line)
abbrev Index := Fin 4

def phi (i : Index) : Digit := [0,4,2,0][i.val]!
def width (i : Index) : Nat := [2610,2551,2512,2537][i.val]!

structure Part (p : Digit) (u : Word) (q : Digit) (v : Word) : Prop where
  endAt : (scan p u).write=q
  next : children (scan p u).ones=v

variable {p q r : Digit} {u v x y : Word}

theorem Part.nil (p : Digit) : Part p [] p [] := ⟨rfl,rfl⟩

theorem Part.join (a : Part p u q x) (b : Part q v r y) :
    Part p (u++v) r (x++y) := by
  constructor
  · rw [scan.append,a.endAt]
    exact b.endAt
  rw [scan.append,a.endAt,pre]
  change children ((scan p u).ones++(scan q v).ones)=_
  rw [children,List.flatMap_append,←children,←children,a.next,b.next]

theorem Part.after (a : Part p u q x) {word : Word} {t : Nat} {z : Word}
    (e : phase t=p) (h : line source word t=u++z) :
    phase (t+u.length)=q ∧ line source word (t+u.length)=z++x := by
  rw [←scan.write,e,a.endAt,sweep h,e,a.next]
  exact ⟨rfl,rfl⟩

theorem Part.whole (a : Part p u q x) {word : Word} {t : Nat}
    (e : phase t=p) (h : line source word t=u) :
    phase (t+u.length)=q ∧ line source word (t+u.length)=x :=
  a.after (z:=[]) e (h.trans (List.append_nil _).symm)

def decode : Nat → Nat → Tape
  | 0,_ => []
  | n+1,z => phase (z%10)::decode n (z/10)

def span : Tape → Nat
  | [] => 0
  | c::w => (if c=3 then 1 else 5)+span w

theorem rawLength (w : Tape) : (children w).length=span w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have f : ∀c : Digit,(birth c).length=if c=3 then 1 else 5 := by decide
    rw [children,List.flatMap_cons,←children,List.length_append,ih,f,span]

end Rule30.ForwardLoom.Bobbin.Fifo.Gear
