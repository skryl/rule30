import Rule30.DoubleRelayFixedMask

/-!
Read the remaining binary input from the current row at either
transfer direction. A controller can select its waiting times
from these readings. The geometric layout itself has no upper
counts stored in unary.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Fixed
open Wire (Tape At site flow)

def unpack : Nat → Tape → Bits
  | 0,_ => []
  | w+1,ds =>
    decide (ds[5*cap w+3]?=some 2)::unpack w (ds.drop (10*cap w+5))

def current (m w n : Nat) (x : Row) : Bits :=
  unpack w ((Wire.inspect (Wire.localRow m n x) n).drop (n-width w))

theorem copyLength (ds : Tape) (n : Nat) (e : ds.length=5) :
    (copies ds n []).length=5*n := by rw [copiesLength,e];rfl

theorem unpacked (bs : Bits) : unpack bs.length (schedule bs)=bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    let r := copies unit (cap bs.length) []
    let s := copies back (cap bs.length) []
    have u : r.length=5*cap bs.length := copyLength _ _ rfl
    have v : s.length=5*cap bs.length := copyLength _ _ rfl
    have e : schedule (b::bs)=r++(tail b++(s++schedule bs)) := by
      rw [schedule,slice]
      unfold r s
      rw [←copyJoin,←copyJoin]
      rfl
    have p : (r++(tail b++(s++schedule bs)))[5*cap bs.length+3]?=some (digit b) := by
      rw [List.getElem?_append_right (by omega),u,show 5*cap bs.length+3-5*cap bs.length=3 by omega]
      rfl
    have t : (r++(tail b++(s++schedule bs))).drop (10*cap bs.length+5)=schedule bs := by
      rw [←List.append_assoc,←List.append_assoc,
        show 10*cap bs.length+5=(r++tail b++s).length by
          rw [List.length_append,List.length_append,u,v,show (tail b).length=5 by rfl];omega,
        List.drop_left]
    rw [List.length_cons,unpack,e,p,t,ih]
    cases b <;> rfl

variable {x : Row} {m n i : Nat} {q b : Bool} {ds : Tape} {bs : Bits}

theorem extract (h : At m x (ds++schedule bs) q) :
    current m bs.length (ds++schedule bs).length x=bs := by
  have e := h.inspect
  unfold Wire.view at e
  rw [current,e,show (ds++schedule bs).length-width bs.length=ds.length by
    rw [List.length_append,length];omega,List.drop_left,unpacked]

theorem now (h : At m x (schedule bs) q) : current m bs.length (width bs.length) x=bs := by
  have e := extract (ds:=[]) h
  rwa [List.nil_append,length] at e

theorem inspectReturn (h : At m x (rest bs) q) (l : i≤cap bs.length) :
    let n := 5*(cap bs.length-i)+width bs.length
    let y := run x (65*i)
    current m bs.length n y=bs ∧ y (site m n)=q := by
  have w := spend (ds:=back) rfl backBit (n:=cap bs.length) (i:=i)
    (rs:=schedule bs) h l
  rw [show copies back (cap bs.length-i) (schedule bs)=
      copies back (cap bs.length-i) []++schedule bs by rw [←copyJoin];rfl] at w
  have e := extract w
  have g := w.bit
  rw [List.length_append,copyLength _ _ (by rfl),length] at e g
  exact ⟨e,g⟩

theorem transfer (h : At m x (rest bs) q) (l : i≤cap bs.length) :
    let n := 5*(cap bs.length-i)+width bs.length
    let y := run x (65*i)
    let a := value (current m bs.length n y)
    let r := y (site m n)
    i<a → Active m y (.credit (a-i-1) i) r := by
  dsimp only
  rw [(inspectReturn h l).1,(inspectReturn h l).2]
  exact credit h

theorem reloaded (h : At m x (schedule bs) q) :
    let k := value (current m bs.length (width bs.length) x)
    let r := x (site m (width bs.length))
    0<k → Live m (begin 0 (sum k r)) x := by
  have e := h.bit
  rw [length] at e
  dsimp only;rw [now h,e];exact restart h

end Rule30.Two.Feedback.Five.Watch.Fold.Fixed
