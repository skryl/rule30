import Rule30.GridDelayFive

/-!
A genuine intermediate read and a second write. Four ticks into an
epoch, the selected target at -12 has already received one toggle.
The next gate uses that updated bit. Changing only -10 selects the
second operation on -12. Both operands can also be varied together.
-/
namespace Rule30.Grid.DelayWord.Five
open Ruler (frame)
open HiddenTile (Strip)
open Receiver (evolved)
open Instruction (Valid low high flag extra command)

def mid (s : Bits) := s.d ^^ (s.a && !s.b)

theorem controls {x : Row} {s : Bits} (h : Ready x s) :
    Valid x ∧ command x=s.a ∧ high x=s.b ∧ extra x=(s.a && s.b) ∧
    low x=2*(s.a && !s.b).toNat+s.b.toNat := by
  have c : ∀ a b d e,
      let p := pack ⟨a,b,d,e⟩
      let q := 2*(p.testBit 8).toNat+(p.testBit 9).toNat
      ((p.testBit 7=decide (q≠0) ∧ p.testBit 11=false) ∧ p.testBit 10=a ∧
        p.testBit 6=b ∧ p.testBit 5=(a && b) ∧ q=2*(a && !b).toNat+b.toNat) := by
    decide +kernel
  change (x (-13+↑(7:Nat))=decide
    (2*(x (-13+↑(8:Nat))).toNat+(x (-13+↑(9:Nat))).toNat≠0) ∧
    x (-13+↑(11:Nat))=false) ∧ x (-13+↑(10:Nat))=s.a ∧ x (-13+↑(6:Nat))=s.b ∧
    x (-13+↑(5:Nat))=(s.a && s.b) ∧
    2*(x (-13+↑(8:Nat))).toNat+(x (-13+↑(9:Nat))).toNat=_
  rw [h.1 7 (by decide),h.1 8 (by decide),h.1 9 (by decide),h.1 11 (by decide),
    h.1 10 (by decide),h.1 6 (by decide),h.1 5 (by decide)]
  exact c s.a s.b s.d s.e

theorem first {x : Row} {s : Bits} (h : Ready x s) :
    let y := frame x 4
    high (frame x 1)=(s.a && !s.b) ∧
    y (-12)=mid s ∧ y (-11)=false ∧ y (-10)=s.a := by
  have z : ∀ a b d e,
      let w := pack ⟨a,b,d,e⟩
      let q := evolved 4 w
      (evolved 1 w).testBit 6=(a && !b) ∧ q.testBit 1=(d ^^ (a && !b)) ∧
      q.testBit 2=false ∧ q.testBit 3=a := by decide +kernel
  have u := view h 4
  change frame x 1 (-13+↑(6:Nat))=(s.a && !s.b) ∧
    frame x 4 (-13+↑(1:Nat))=mid s ∧ frame x 4 (-13+↑(2:Nat))=false ∧
    frame x 4 (-13+↑(3:Nat))=s.a
  rw [view h 1 6 (by decide),u 1 (by decide),u 2 (by decide),u 3 (by decide)]
  exact z s.a s.b s.d s.e

def set (y : Row) (c d : Bool) := replace (replace y (-10) c) (-12) d
def configured (s : Bits) (c d : Bool) :=
  ((evolved 4 (pack s) >>> 1) &&& 506)+4*c.toNat+d.toNat

set_option maxHeartbeats 4000000 in
theorem control_table (s : Bits) (c d : Bool) :
    (∀ i : Fin 9,
      (if i.val=0 then d else if i.val=2 then c else
        (evolved 4 (pack s)).testBit (i.val+1))=(configured s c d).testBit i.val) ∧
    (evolved 4 (configured s c d)).testBit 0=(d ^^ (!c)) := by
  have z : ∀ a b u v c d,
      let s : Bits := ⟨a,b,u,v⟩
      (∀ i : Fin 9,
        (if i.val=0 then d else if i.val=2 then c else
          (evolved 4 (pack s)).testBit (i.val+1))=(configured s c d).testBit i.val) ∧
      (evolved 4 (configured s c d)).testBit 0=(d ^^ (!c)) := by decide +kernel
  exact z s.a s.b s.d s.e c d

theorem choose {x : Row} {s : Bits} (h : Ready x s) (c d : Bool) :
    let z := set (frame x 4) c d
    frame z 1 (-13)=(frame x 4 (-13) ^^ d) ∧ frame z 4 (-12)=(d ^^ (!c)) := by
  have f := view h 4
  have g : Strip (set (frame x 4) c d) (-12) 9 (configured s c d) := by
    intro i l
    have p := f (i+1) (by omega)
    rw [show (-13:Int)+↑(i+1:Nat)= -12+↑i by omega] at p
    simp only [set,replace,show (-12:Int)+↑i= -12 ↔ i=0 by omega,
      show (-12:Int)+↑i= -10 ↔ i=2 by omega,p]
    exact (control_table s c d).1 ⟨i,l⟩
  refine ⟨?_,((Receiver.cone g 4) 0 (by decide)).trans (control_table s c d).2⟩
  change (frame x 4 (-13) ^^ (d || frame x 4 (-11)))=_
  rw [(first h).2.2.1,Bool.or_false]

theorem chain {x : Row} {s : Bits} (h : Ready x s) :
    let y := frame x 4
    y (-12)=(s.d ^^ high (frame x 1)) ∧
    frame x 5 (-13)=(y (-13) ^^ y (-12)) ∧
    frame x 8 (-12)=(y (-12) ^^ !(y (-10))) := by
  have a := first h
  have u : set (frame x 4) (frame x 4 (-10)) (frame x 4 (-12))=frame x 4 := by
    funext i
    rw [set,replace,replace]
    split
    · congr 1;omega
    split
    · congr 1;omega
    rfl
  have g := choose h (frame x 4 (-10)) (frame x 4 (-12))
  dsimp only at g
  rw [u,←Ruler.add,←Ruler.add] at g
  exact ⟨a.2.1.trans (by rw [a.1];rfl),g⟩

theorem reset_d {x : Row} {s : Bits} (h : Ready x s) (d : Bool) :
    Ready (replace x (-12) d) {s with d} := by
  have f : ∀ a b u v d,∀ i : Fin 17,
      (if i.val=1 then d else (pack ⟨a,b,u,v⟩).testBit i.val)=
        (pack ⟨a,b,d,v⟩).testBit i.val := by decide +kernel
  constructor
  · intro i l
    simp only [replace,show (-13:Int)+↑i= -12 ↔ i=1 by omega,h.1 _ l]
    exact f s.a s.b s.d s.e d ⟨i,l⟩
  intro i l
  rw [replace,if_neg (by omega),h.2 _ l]

/-- The registered D at the end of the first operation acts as
the physical control input to E at the next operation. -/
theorem feedback {x : Row} {s : Bits} (h : Ready x s) (d : Bool) :
    let y := frame x 8
    let w := advance s
    frame (replace y (-12) d) 8 (-13)=(w.e ^^ !(d && (w.a || w.b))) := by
  exact congrArg Bits.e (holds (update (reset_d (update h) d)))

theorem autonomous (m : Nat) :
    let x := frame seed (8*m)
    let s := read x
    let w := read (frame seed (8*(m+1)))
    Valid x ∧ command x=s.a ∧ w=advance s ∧
      frame seed (8*m+4) (-12)=(s.d ^^ high (frame seed (8*m+1))) ∧
      w.d=(frame seed (8*m+4) (-12) ^^ !(frame seed (8*m+4) (-10))) ∧
      frame seed (8*(m+2)) (-13)=(w.e ^^ !(w.d && (w.a || w.b))) := by
  dsimp only
  rw [register,register,phase]
  have p := controls (forever m)
  have q := chain (forever m)
  dsimp only at q
  rw [←Ruler.add,←Ruler.add,←Ruler.add,←Ruler.add] at q
  have g : frame seed (8*m+8) (-12)=(advance (phase m)).d := by
    rw [Ruler.add]
    exact congrArg Bits.d (holds (update (forever m)))
  exact ⟨p.1,p.2.1,rfl,q.1,g.symm.trans q.2.2,
    congrArg Bits.e (register (m+2))⟩

end Rule30.Grid.DelayWord.Five
