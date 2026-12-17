import Rule30.GridDelayPositions

/-!
A controlled increment modulo eight. Read the two low cells as the
successor of the low digit in cyclic order. The same decoding is used
before and after. The third bit is a generated ray, at -7. When the
low digit is three, the new high bit controls a further XOR at -8.
-/
namespace Rule30.Grid.DelayWord.Octet
open Ruler (frame)
open Increment (Digit Holds add)
open Supply (row time digit)
open Reservoir (tap)

def value (q : Digit) (b : Bool) := 4*b.toNat+(q.val+3)%4
def read (y : Row) := 4*(y (-7)).toNat+
  (2*(y (-5)).toNat+(y (-4)).toNat+3)%4
def operand (x u v : Word) (k : Nat) :=
  Increment.sum 1 (digit x u v k) (Drift.direction v)
def before (x u v : Word) (k : Nat) := frame (row x u v k 1) (time x u v k+1)
def after (x u v : Word) (k : Nat) := frame (row x u v k 1) (time x u v k+9)

theorem digits {y : Row} {q : Digit} (h : Holds y 0 q) :
    2*(y (-5)).toNat+(y (-4)).toNat=q.val := by
  have p := h 0 (by decide)
  have r := h 1 (by decide)
  rw [show (0:Int)-5+↑(0:Nat)= -5 by omega] at p
  rw [show (0:Int)-5+↑(1:Nat)= -4 by omega] at r
  rw [p,r]
  exact (show ∀ q : Digit, 2*((Increment.enc q).testBit 0).toNat+
    ((Increment.enc q).testBit 1).toNat=q.val by decide) q

theorem decode {y : Row} {q : Digit} (h : Holds y 0 q) :
    read y=value q (y (-7)) := by rw [read,digits h,value]

theorem arithmetic : ∀ (q : Digit) (s b : Bool),
    value (add q s) (Tape.second q s (decide (q.val≠3)) b)=(value q b+s.toNat)%8 := by
  decide +kernel

theorem ready (x u v : Word) (l : x.length=u.length) (k : Nat) :
    Holds (before x u v k) 0 (operand x u v k) ∧
    Holds (after x u v k) 0 (add (operand x u v k) (Drift.direction v)) ∧
    after x u v k (-6)=Tape.first (operand x u v k) (Drift.direction v)
      (decide ((operand x u v k).val≠3)) ∧
    after x u v k (-7)=Tape.second (operand x u v k) (Drift.direction v)
      (decide ((operand x u v k).val≠3)) (before x u v k (-7)) := by
  have z := Supply.write x u v l k 1
  dsimp only at z
  rw [Reservoir.redundancy v x u l k] at z
  exact ⟨z.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1⟩

theorem step (x u v : Word) (l : x.length=u.length) (k : Nat) :
    read (after x u v k)=(read (before x u v k)+(Drift.direction v).toNat)%8 := by
  obtain ⟨h,g,_,f⟩ := ready x u v l k
  rw [decode h,decode g,f,arithmetic]

theorem carry (x u v : Word) (l : x.length=u.length) (k : Nat)
    (q : operand x u v k=0) :
    read (before x u v k)%4=3 ∧
    after x u v k (-7)=(before x u v k (-7) ^^ Drift.direction v) ∧
    frame (row x u v k 1) (time x u v k+10) (-8)=
      (after x u v k (-8) ^^ after x u v k (-7)) := by
  obtain ⟨h,_,g,f⟩ := ready x u v l k
  rw [q] at h g f
  have w (s : Bool) : Tape.first 0 s (decide ((0:Digit).val≠3))=false := by
    cases s <;> rfl
  rw [w] at g
  refine ⟨?_,?_,?_⟩
  · rw [decode h]
    exact (show ∀ b,value 0 b%4=3 by decide) _
  · rw [f]
    exact (show ∀ s b,Tape.second 0 s (decide ((0:Digit).val≠3)) b=(b ^^ s) by decide) _ _
  have r : frame (row x u v k 1) (time x u v k+10) (-8)=
      localRule (after x u v k (-8)) (after x u v k (-7)) (after x u v k (-6)) :=
    HiddenTile.advance _ (time x u v k+9) (-8)
  rw [r,g,localRule,Bool.or_false]

theorem operand_of {x u v : Word} {k : Nat} {q : Digit} (l : x.length=u.length)
    (h : Holds (after x u v k) 0 (add q (Drift.direction v))) : operand x u v k=q := by
  have e := (digits (ready x u v l k).2.1).symm.trans (digits h)
  exact (show ∀ (a b : Digit) (s : Bool),(add a s).val=(add b s).val → a=b by decide) _ _ _ e

/-- Every three-bit operand occurs, with arbitrary values on any
number of following taps. The third word v may be fixed throughout. -/
theorem all_inputs (u v : Word) (k n b : Nat) (f : Nat → Bool)
    (l : u.length=n+3) (small : b<8) :
    ∃ x : Word,x.length=u.length ∧ read (before x u v k)=b ∧
      read (after x u v k)=(b+(Drift.direction v).toNat)%8 ∧
      ∀ i<n,before x u v k (tap 1 (i+1))=f i := by
  let q : Digit := ⟨(b+1)%4,by omega⟩
  let w : Nat → Bool := fun i => if i=0 then decide (4≤b) else f (i-1)
  obtain ⟨x,h,g,t⟩ := Supply.emit u v k (n+1) 1 (add q (Drift.direction v)) w l 1 (by decide)
  have a := (ready x u v h k).1
  rw [operand_of (v:=v) (k:=k) h g] at a
  have p : before x u v k (-7)=decide (4≤b) := by
    have z := t 0 (by omega)
    rw [show tap 1 0= -7 from Reservoir.positions 1 0] at z
    exact z
  have d : read (before x u v k)=b := by
    rw [decode a,p]
    exact (show ∀ i : Fin 8,value ⟨(i.val+1)%4,Nat.mod_lt _ (by decide)⟩ (decide (4≤i.val))=i.val by
      decide) ⟨b,small⟩
  refine ⟨x,h,d,(step x u v h k).trans (by rw [d]),?_⟩
  intro i e
  exact t (i+1) (by omega)

/-- Independent settings of the new high bit and its next XOR target. -/
theorem downstream (u v : Word) (k : Nat) (b c : Bool) (l : u.length=4) :
    ∃ x : Word,x.length=u.length ∧ read (before x u v k)%4=3 ∧
      after x u v k (-7)=b ∧ after x u v k (-8)=c ∧
      frame (row x u v k 1) (time x u v k+10) (-8)=(c ^^ b) := by
  obtain ⟨x,h,g,t⟩ := Supply.complete u v k 2 1 (add 0 (Drift.direction v))
    (fun i => if i=0 then b else c) l
  have r := carry x u v h k (operand_of h g)
  have a : after x u v k (-7)=b := by
    have z := t 0 (by decide)
    rw [show tap 1 0= -7 from Reservoir.positions 1 0] at z
    exact z
  have d : after x u v k (-8)=c := by
    have z := t 1 (by decide)
    rw [show tap 1 1= -8 from Reservoir.positions 1 1] at z
    exact z
  exact ⟨x,h,r.1,a,d,r.2.2.trans (by rw [a,d])⟩

end Rule30.Grid.DelayWord.Octet
