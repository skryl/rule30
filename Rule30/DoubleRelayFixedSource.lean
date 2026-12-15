import Rule30.DoubleRelayFixedRead

/-!
At an allocated Y group the current raw head and unconsumed bits
determine whether the instruction is active. For a split input
use the chosen number of low field bits on the first pass. Use
the whole remaining field on every further pass.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Fixed
open Wire (Tape At site)

def prelude (w i : Nat) (b : Bool) :=
  copies unit (cap w-i) []++(tail b++copies back (cap w) [])

def remaining (w i : Nat) := width (w+1)-5*i

def test (m w i : Nat) (x : Row) :=
  let n := remaining w i
  let ds := Wire.inspect (Wire.localRow m n x) n
  decide (ds[5*(cap w-i)+3]?=some 2)

variable {x : Row} {m i : Nat} {q b : Bool} {bs : Bits}

theorem inspectDebit (h : At m x (schedule (b::bs)) q) (l : i≤cap bs.length) :
    let n := remaining bs.length i
    let y := run x (65*i)
    current m bs.length n y=bs ∧ y (site m n)=q ∧ test m bs.length i y=b := by
  have w := spend (ds:=unit) rfl unitBit (n:=cap bs.length) (i:=i)
    (rs:=tail b++rest bs) h l
  have p : copies unit (cap bs.length-i) (tail b++rest bs)=prelude bs.length i b++schedule bs := by
    rw [prelude,List.append_assoc,List.append_assoc,←copyJoin back,←copyJoin unit]
    rfl
  rw [p] at w
  have e := extract w
  have g := w.bit
  have f := w.inspect
  unfold Wire.view at f
  have t : (prelude bs.length i b++schedule bs).length=remaining bs.length i := by
    rw [←p,copiesLength,List.length_append,restLength,remaining,width,
      show unit.length=5 by rfl,show (tail b).length=5 by rfl]
    omega
  rw [t] at e g f
  refine ⟨e,g,?_⟩
  rw [test,f,←p,show copies unit (cap bs.length-i) (tail b++rest bs)=
      copies unit (cap bs.length-i) []++(tail b++rest bs) by rw [←copyJoin];rfl]
  rw [List.getElem?_append_right (by rw [copyLength _ _ rfl];omega),copyLength _ _ (by rfl),
    show 5*(cap bs.length-i)+3-5*(cap bs.length-i)=3 by omega]
  cases b <;> rfl

theorem pay (h : At m x (schedule (b::bs)) q) (l : i≤cap bs.length) (rank : Nat) :
    let n := remaining bs.length i
    let y := run x (65*i)
    let u := current m bs.length n y
    let j := value (u.take rank)
    let a := value u-j
    let d := test m bs.length i y
    i<j → Active m y (.debit (a+i) (j-i) d) (y (site m n)) := by
  have f := inspectDebit h l
  dsimp only
  rw [f.1,f.2.1,f.2.2]
  have g := joinValue (bs.take rank) (bs.drop rank)
  rw [List.take_append_drop] at g
  exact debit h (by omega)

end Rule30.Two.Feedback.Five.Watch.Fold.Fixed
