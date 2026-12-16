import Rule30.QueueDialBatonSocket

/-! A finite initial sweep at the exact Drum addresses. The first 115 blocks of each visit idle in place of the status tests. The same Rail command follows. -/
namespace Rule30.Penta.Dial.Baton
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Print (stepBy pulse)
open Rail (Slot Frame Pair dual)
open Cord (Ready)
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {s r a : Digit} {b : Bool} {u v w : Word} {P A B : Tape}
open Routing Routing.Op
open Control hiding Word Live

def stride (P : Tape) := 254+41*P.length
def idle := List.replicate 115 false
def job (P : Tape) (z : Slot) := idle++Rail.script P z
def body (P A : Tape) := A.flatMap (fun z => job P (some z))
def program (P A : Tape) := job P none++body P A
def width (P A : Tape) := stride P*(A.length+1)

def install (u : Word) : Row := fun i =>
  if i<0 then Five.load u entrance i else (Five.packet 0).testBit i.toNat
def board (P A : Tape) := install (program P A)

theorem mounted (u : Word) : Live (install u) u entrance 0 := by
  refine ⟨fun i l => if_pos l,?_⟩
  intro j _
  rw [install,if_neg (by omega),Int.zero_add,show (j:Int).toNat=j by omega]

theorem west (u : Word) (i : Int) (l : i< -943-12238*↑(18+3*u.length:Nat)) :
    install u i=Recurrent.ground (i-88) := by
  have g := prefixTail u (i+4) (by omega)
  rw [west4,show i+4-4=i by omega,Five.Dwell.profile,if_pos (by omega)] at g
  rw [install,if_pos (by omega),g,show i+4-92=i-88 by omega]

theorem east (u : Word) (i : Int) (l : 7<i) : install u i=false := by
  rw [install,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show Five.packet 0<2^8 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem idleValue (s : Digit) : Five.eval idle s=s :=
  (by decide +kernel : ∀i:Digit,Five.eval idle i=i) _

theorem jobLength (P : Tape) (z : Slot) : (job P z).length=stride P := by
  rw [job,List.length_append,Rail.span,show idle.length=115 by decide]
  unfold Rail.width stride;omega

theorem jobValue (P : Tape) (z : Slot) (s : Digit) :
    Five.eval (job P z) s=Rail.after s z := by
  rw [job,Five.compose,idleValue,Rail.phase]

theorem lengths (P A : Tape) : (body P A).length=stride P*A.length := by
  induction A with
  | nil => simp [body]
  | cons z A ih =>
    change (job P (some z)++body P A).length=_
    rw [List.length_append,jobLength,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem programLength (P A : Tape) : (program P A).length=width P A := by
  rw [program,List.length_append,jobLength,lengths,width,Nat.mul_succ,Nat.add_comm]

theorem bodyValue (P A : Tape) (s : Digit) : Five.eval (body P A) s=Five.eval (Cord.input P A) s := by
  induction A generalizing s with
  | nil => rfl
  | cons z A ih =>
    change Five.eval (job P (some z)++body P A) s=_
    rw [Five.compose,jobValue,ih,Cord.input,Cord.input,List.map_cons,Rail.head,Five.compose,Rail.phase]

theorem programValue (P A : Tape) : Five.eval (program P A) 0=entering P A := by
  rw [program,Five.compose,jobValue,(Rail.skip P _).2,bodyValue];rfl

theorem split (P A B : Tape) (z : Digit) :
    program P (A++z::B)=program P A++(job P (some z)++body P B) := by
  simp only [program,body,List.flatMap_append,List.flatMap_cons,List.append_assoc]

theorem firstJob (P A B : Tape) (z : Digit) :
    Live (stepBy (board P (A++z::B)) (width P A))
      (job P (some z)++body P B) entrance (entering P A) := by
  have h := mounted (program P (A++z::B))
  change Live (board P (A++z::B)) _ _ _ at h
  rw [split] at h
  have k := h.execute
  rw [programLength,programValue] at k
  exact k

end Rule30.Penta.Dial.Baton
