import Rule30.BobbinGuardTrial

/-! A final high of residue four and the same write residue force
four trailing zeros. Consequently one Y write spans a factor
strictly greater than 32 in the binary launch clock. -/
namespace Rule30.ForwardLoom.Bobbin.Guard
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line)
open Queue.Binary (body age)
open Fifo (phase scan Tape)
open Fifo.Lace (Pairs)
open Fifo.Lace.Return (input)
set_option Elab.async false
set_option maxRecDepth 12000

variable {t j : Nat} {v : Word} {u : Pairs} {xs : Tape}

theorem tailWeight (p : phase (t+v.length)=4)
    (h : (scan (phase t) v).ones=xs++[4]) :
    16*(body v+2)≤17*2^v.length := by
  induction v generalizing t xs with
  | nil => have := congrArg List.length h;simp [scan] at this
  | cons b v ih =>
    rw [List.length_cons,show t+(v.length+1)=t+1+v.length by omega] at p
    rw [scan,←phase.add] at h
    rw [body,List.length_cons,Nat.pow_succ]
    cases b with
    | false =>
      have := ih (xs:=xs) p h
      rw [show false.toNat=0 from rfl]
      omega
    | true =>
      rw [show true.toNat=1 from rfl]
      change phase t::(scan (phase (t+1)) v).ones=xs++[4] at h
      cases xs with
      | nil =>
        obtain ⟨a,e⟩ := List.cons.inj h
        have z := Fifo.BoardTail.noHigh _ e
        have l : 4≤v.length := by
          have q : t%5=4 := congrArg Fin.val a
          have r : (t+1+v.length)%5=4 := congrArg Fin.val p
          omega
        have u : 16≤2^v.length := Nat.pow_le_pow_right (by decide : 0<2) l
        omega
      | cons r xs =>
        have := ih p (List.cons.inj h).2
        omega

theorem ratio (h : Window u j) (l : 5≤Width u j) :
    32*age j (line source (input u) j)<age (j+1) (line source (input u) (j+1)) := by
  obtain ⟨_,p,⟨v,z,y⟩,xs,e⟩ := h
  have a := tailWeight (xs:=xs) p e
  rw [Width,z,List.length_cons] at l
  rw [z,body,List.length_cons,Nat.pow_succ,show true.toNat=1 from rfl] at a
  have u : 16≤2^v.length := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤v.length by omega)
  rw [z,y,age,age,Nat.mul_left_comm 32,Nat.pow_succ,Nat.mul_assoc,
    Queue.Binary.appended,body,show true.toNat=1 from rfl,show body Y=35 from rfl]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

end Rule30.ForwardLoom.Bobbin.Guard
