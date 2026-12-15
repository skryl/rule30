import Rule30.CompassBellApertureCompare

/-!
Decode the shape of each half of the raw initial tag tape. Count
six-bit packets until the separator or end. Retain just the last
literal, never scan the generated queues. For any fixed h a single
Rule 30 Encoding takes the actual binary words given to the source.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Physical

open Watched (alarm)
open Watched.Control (probe encoding)
open Watched.Control.Twelve

def count : Bits → Nat × Bool × Bits
  | false::false::false::b::false::false::w =>
    let (k,p,u) := count w
    (k+1, if k=0 then b else p,u)
  | _::_::_::_::_::_::w => (0,false,w)
  | _ => (0,false,[])

private theorem skip (b : Bool) (k : Nat) {p : Bool} {u v : Bits}
    (e : count u=(k,p,v)) (a : 0<k) (n : Nat) :
    count (copies (issue b) n++u)=(n+k,p,v) := by
  induction n with
  | zero => simpa [copies] using e
  | succ n ih =>
    rw [copies,List.append_assoc]
    change count (false::false::false::b::false::false::(copies (issue b) n++u))=_
    rw [count,ih]
    simp [show n+k≠0 by omega,Nat.succ_add]

private theorem parse_side (h m : Nat) (p : Bool) (s v : Bits)
    (a : s=gap ∨ s=stop) :
    count (half h m p s++v)=(2^h*(2*m+1),p,v) := by
  have e : count (issue p++((data false++s)++v))=(1,p,v) := by
    rcases a with rfl|rfl <;> rfl
  have z : 0<2^h := Nat.pow_pos (by decide)
  have u : count (copies (issue p) (2^h)++((data false++s)++v))=(2^h,p,v) := by
    have r := skip p 1 e (by decide) (2^h-1)
    rw [show 2^h-1+1=2^h by omega] at r
    rw [show copies (issue p) (2^h)=copies (issue p) (2^h-1)++issue p by
      conv => lhs;rw [show 2^h=2^h-1+1 by omega,combine]
      rfl,List.append_assoc]
    exact r
  rw [half,portion,List.append_assoc _ _ v,List.append_assoc,Nat.mul_add,Nat.mul_one]
  exact skip true _ u z _

structure Part where
  major : Nat
  low : Bool
  deriving DecidableEq, Repr

def parts (h : Nat) (u : Bits) : Part × Part :=
  let (a,p,v) := count u
  let (b,q,_) := count v
  (⟨a/2^h/2,p⟩,⟨b/2^h/2,q⟩)

theorem parsed (h m n : Nat) (p q : Bool) :
    parts h (tape h m n p q)=(⟨m,p⟩,⟨n,q⟩) := by
  have e := parse_side h n q stop [] (.inr rfl)
  rw [List.append_nil] at e
  have t (j : Nat) : 2^h*(2*j+1)/2^h/2=j := by
    rw [Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
    omega
  simp only [parts,tape,parse_side h m p gap _ (.inl rfl),e,t]

def code (h : Nat) (c : Nat → Nat → Nat) : Encoding :=
  let d := fun w => depth (c (parts h w).1.major (parts h w).2.major) (parts h w).1.major
  let r := fun w => depth (c (parts h w).1.major (parts h w).2.major) (parts h w).2.major
  let x := fun w => payload (parts h w).1.low (parts h w).2.low
  encoding (fun w => Cargo.instructions (r w) probe) (fun w => pack (d w+2) (x w))

theorem installed (h : Nat) (c : Nat → Nat → Nat) (m n : Nat) (p q : Bool) :
    (code h c).row (tape h m n p q)=row (c m n) m n p q := by
  unfold code
  let d := fun w => depth (c (parts h w).1.major (parts h w).2.major) (parts h w).1.major
  let r := fun w => depth (c (parts h w).1.major (parts h w).2.major) (parts h w).2.major
  let x := fun w => payload (parts h w).1.low (parts h w).2.low
  have e := Cargo.fixed_program d r x (fun _ => []) (tape h m n p q)
  simp only [d,r,x,parsed] at e
  exact e

theorem encoded (h : Nat) (c : Nat → Nat → Nat) (m n : Nat) (p q : Bool) :
    Halts CTS.next target.marked (CTS.initial Digits.program (tape h m n p q)) ↔
      alarm.eventually ((code h c).row (tape h m n p q)) := by
  rw [installed]
  exact correct h _ _ _ _ _

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Physical
