import Rule30.TrackVoltageRaw

/-! The initial age is a low-bit fingerprint of the command date.
Each source letter contributes a bijective base-256 digit. One
extra letter after the shorter word can carry into the next digit. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false
namespace Stamp
open Track (machine)
open Queue.Flare.Focus.Path (live)


def value (w : Word) := body (Weave.input w)
def need (n m : Nat) := 8*n + if m=n then 0 else if m=n+1 then 9 else 10

theorem digit (b : Bool) (w : Word) :
    value (b::w)=256+b.toNat+256*value w := by
  rw [value,Weave.input,List.flatMap_cons,Queue.Binary.appended]
  cases b <;> rfl

theorem decode (u v : Word) (l : u.length≤v.length)
    (p q : Nat) (e : value u+2^need u.length v.length*p=
                     value v+2^need u.length v.length*q) :
    u=v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      rw [digit,show value []=0 from rfl,List.length_nil] at e
      cases v with
      | nil =>
        rw [show value []=0 from rfl,show 2^need 0 [b].length=512 from rfl] at e
        cases b <;> simp [Bool.toNat] at e <;> omega
      | cons c v =>
        rw [digit,show 2^need 0 (b::c::v).length=1024 from rfl] at e
        cases b <;> cases c <;> simp [Bool.toNat] at e <;> omega
  | cons b u ih =>
    cases v with
    | nil => simp at l
    | cons c v =>
      have z : need (b::u).length (c::v).length=8+need u.length v.length := by
        simp only [need,List.length_cons,Nat.succ.injEq,Nat.mul_succ]
        split <;> first | omega | split <;> omega
      rw [digit,digit,z,Nat.pow_add,show 2^8=256 from rfl,Nat.mul_assoc 256,
        Nat.mul_assoc 256] at e
      have h : b=c := by
        cases b <;> cases c <;> simp [Bool.toNat] at e ⊢ <;> omega
      rw [h] at e
      rw [h,ih v (by simp only [List.length_cons] at l;omega) (by omega)]

def stamp (P w : Word) (j : Nat) :=
  Queue.Binary.elapsed (table P) (Weave.input w) j+2^j
def Genuine (P w : Word) (j : Nat) := live (table P) (Weave.input w) j

variable {P w : Word} {i j : Nat}

theorem aligned (h : Genuine P w j) :
    2*value w+5+stamp P w j=2^(j+1)*(body (atRank P w j).tape+3) := by
  let c : Clock := {Span.clock P with E:=age 0 (Weave.input w)}
  have e := (Queue.Binary.reaches (c:=c) (show c.E=age 0 (Weave.input w) from rfl) h).2.1
  change age 0 (Weave.input w)+Queue.Binary.elapsed (table P) (Weave.input w) j=
    age j (atRank P w j).tape at e
  rw [age,Nat.pow_zero,Nat.one_mul,←value] at e
  rw [stamp,←Nat.add_assoc,e,age,Nat.pow_succ,Nat.mul_assoc,
    show 2*(body (atRank P w j).tape+3)=2*body (atRank P w j).tape+5+1 by omega,
    Nat.mul_succ (2^j) (2*body (atRank P w j).tape+5)]

theorem strict (h : Genuine P w j) (l : i<j) : stamp P w i<stamp P w j := by
  let c : Clock := {Span.clock P with E:=age 0 (Weave.input w)}
  have e : c.E=age 0 (Weave.input w) := rfl
  have g : Queue.Binary.Loaded c (table P) := Span.header P
  exact Nat.add_lt_add_of_lt_of_le (Queue.Binary.earlier g e h l)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt l))

end Stamp
end Rule30.QueueVeto.FuseTrack
