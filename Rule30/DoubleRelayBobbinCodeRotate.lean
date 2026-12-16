import Rule30.DoubleRelayBobbinCodeInput

/-! Five banks of m phases. The same dictionary is rotated through
the five banks. It suffices to verify every appendant at tail zero.
In a dictionary with a singleton first entry, spacing the original
bits m sites apart also gives an exact reduction in reverse. -/
namespace Rule30.DoubleRelay.Bobbin.Code
open ForwardLoom.Bobbin.Fifo
open HiddenTile.Ivy.Fifo (Word line)
open CTS (Program)
set_option Elab.async false

def rot (q : Digit) (xs : Tape) := xs.map (fun r => q+r)
def origin (p : Program) : Position p := ⟨0,p.positive⟩
def place (p : Program) (m : Nat) (q : Digit) := shift (origin p) (m*q.val)
def aligned (p : Program) (m : Nat) : Alignment p := fun i q => i=place p m q

variable {p : Program} {key : Key p} {m : Nat}

structure Pattern (key : Key p) (m : Nat) : Prop where
  size : p.size=m*5
  nonempty : ∀i,key i≠[]
  rotate : ∀i q,key (shift i (m*q.val))=rot q (key i)
  tail : ∀i,shift (origin p) (p.rules i).length=place p m (send 0 (key i)).write
  fill : ∀i,(send 0 (key i)).ones=encode key (origin p) (p.rules i)

theorem rotated (q d : Digit) (xs : Tape) :
    send (q+d) xs=⟨q+(send d xs).write,rot q (send d xs).ones⟩ := by
  have w (q d i : Digit) : next (q+d) i=q+next d i ∧ put (q+d) i=rot q (put d i) :=
    by decide +revert
  induction xs generalizing d with
  | nil => rfl
  | cons i xs ih =>
    rw [send.cons,send.cons,(w q d i).1,ih,(w q d i).2]
    simp [pre,rot]

theorem sendAt (q : Digit) (xs : Tape) :
    send q xs=⟨q+(send 0 xs).write,rot q (send 0 xs).ones⟩ := by
  have z := rotated q 0 xs
  rwa [show q+0=q from (by decide : ∀u : Digit,u+0=u) q] at z

theorem shiftSwap (i : Position p) (n k : Nat) :
    shift (shift i n) k=shift (shift i k) n := by rw [add,add,Nat.add_comm]

theorem encoded (v : Pattern key m) (i : Position p) (q : Digit) (w : Word) :
    encode key (shift i (m*q.val)) w=rot q (encode key i w) := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    rw [encode,encode,v.rotate,shiftSwap,ih]
    cases b <;> simp [rot]

theorem placeAt (h : p.size=m*5) (n : Nat) :
    shift (origin p) (m*n)=place p m (phase n) := by
  apply Fin.ext
  simp only [shift,place,origin,Nat.zero_add,h,phase,Nat.mul_mod_mul_left,Nat.mod_mod]

theorem part (v : Pattern key m) (q : Digit) (n : Nat) (d : Digit)
    (h : shift (origin p) n=place p m d) :
    shift (place p m q) n=place p m (q+d) := by
  rw [place,shiftSwap,h,place,add,←Nat.mul_add,Nat.add_comm d.val,placeAt v.size]
  rfl

theorem valid (v : Pattern key m) : Valid key (aligned p m) := by
  refine ⟨v.nonempty,?_⟩
  intro i j q h
  change j=place p m q at h
  subst j
  rw [sendAt q,v.fill]
  exact ⟨(encoded v _ q _).symm,part v q _ _ (v.tail i)⟩

def spread (m : Nat) (w : Word) := w.flatMap (fun b => b::List.replicate (m-1) false)

theorem positive (v : Pattern key m) : 0<m := by
  have e := p.positive
  rw [v.size] at e
  omega

theorem length (m : Nat) (u : 0<m) (w : Word) :
    (spread m w).length=m*w.length := by
  induction w with
  | nil => simp [spread]
  | cons b w ih =>
    rw [spread,List.flatMap_cons,List.length_append,←spread,ih,List.length_cons,
      List.length_replicate,List.length_cons,Nat.mul_succ]
    omega

theorem rearAt (v : Pattern key m) (w : Word) :
    aligned p m (rear (CTS.initial p (spread m w))) (phase w.length) := by
  change shift (origin p) (spread m w).length=_
  rw [length _ (positive v),placeAt v.size]

private theorem padding (key : Key p) (i : Position p) (n : Nat) :
    encode key i (List.replicate n false)=[] := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,encode];exact ih _

theorem restore (v : Pattern key m) (sing : key (origin p)=[0]) (n : Nat) (w : Word) :
    encode key (place p m (phase n)) (spread m w)=(scan (phase n) w).ones := by
  induction w generalizing n with
  | nil => rfl
  | cons b w ih =>
    have e : shift (place p m (phase n)) (b::List.replicate (m-1) false).length=
        place p m (phase (n+1)) := by
      have z := positive v
      rw [List.length_cons,List.length_replicate,Nat.sub_add_cancel z,
        ←placeAt v.size,add,←Nat.mul_succ,placeAt v.size]
    rw [spread,List.flatMap_cons,←spread,append,e,ih,encode,padding,place,v.rotate,sing,
      scan,←phase.add]
    have eq : phase n+0=phase n := by exact (by decide : ∀q : Digit,q+0=q) _
    cases b <;> simp [pre,rot,eq]

theorem reverse (v : Pattern key m) (sing : key (origin p)=[0]) (w : Word) :
    Halts CTS.next CTS.halted (CTS.initial p (spread m w)) ↔
      Halts CTS.next CTS.halted (CTS.initial ForwardLoom.Bobbin.source w) := by
  have h : Holds key (aligned p m) (CTS.initial p (spread m w)) (scan 0 w) := by
    constructor
    · exact (restore v sing 0 w).symm
    have e : (scan 0 w).write=phase w.length := by
      simpa only [Nat.zero_add] using scan.write 0 w
    rw [e]
    exact rearAt v w
  exact (drain (valid v) h).trans (halt w).symm

end Rule30.DoubleRelay.Bobbin.Code
