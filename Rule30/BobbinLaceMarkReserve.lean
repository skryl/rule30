import Rule30.BobbinLaceMarkBoard

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
set_option Elab.async false

/-! Room for the physical trigger inside the true write.
The second high of the generated tape supplies exponential slack. -/
open QueueVeto.Compare (Board)
open QueueVeto.Bobbin (program)
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Binary (body)

theorem light (v w : Word) :
    2^(v++true::w).length+2^v.length≤body (v++true::w)+1 := by
  induction v with
  | nil =>
    have := (Queue.Binary.bounds w).1
    rw [List.nil_append,List.length_cons,List.length_nil,Nat.pow_succ,Nat.pow_zero,
        Queue.Binary.body,Bool.toNat_true]
    omega
  | cons b v ih =>
    rw [List.cons_append,List.length_cons,List.length_cons,Nat.pow_succ,Nat.pow_succ,
        Queue.Binary.body]
    omega

variable (u : Pairs) (k : Nat)

theorem exactWidth (h : same u) :
    (line source (input u) (index u.length)).length=width u.length := by
  have d := length u
  rw [(bound u).2.mpr h,(agrees u).mpr h,Bool.not_true,Bool.toNat_false] at d
  omega

theorem reserve (h : same u) :
    2^width u.length+2^(20*u.length+10)≤body (line source (input u) (index u.length)) := by
  let v := List.replicate (20*u.length+8) false++[false]
  let w := rest.drop 2++children (u.flatMap thirds)
  have e : margin u=v++true::w := by
    unfold margin v w back
    rw [List.append_assoc]
    rfl
  have l : v.length=20*u.length+9 := by
    unfold v;rw [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  have p := light v w
  rw [l] at p
  rw [←exactWidth u h,arrived u h,e,List.length_cons,Nat.pow_succ,
      show 20*u.length+10=20*u.length+9+1 by omega,Nat.pow_succ 2 (20*u.length+9),
      Queue.Binary.body,Bool.toNat_true]
  omega

theorem emit (n : Nat) : Queue.Binary.emit program (index n) true=[false] := by
  have e : Queue.phase program (3*index n)=⟨3,by decide⟩ := by
    apply Fin.ext
    change 3*index n/3%5=3
    unfold index;omega
  rw [Queue.Binary.emit,Queue.production,e];rfl

theorem inTime (h : same u) (l : k<2^(20*u.length+9)) :
    (board u k).trigger+72<Board.commandAt (input u) (index u.length+1) := by
  refine (matchesAt u k).inTime ((agrees u).mpr h) (exactWidth u h) ?_ ?_
  · change 2^width u.length+2*k+2≤body (line source (input u) (index u.length))
    have p := reserve u h
    rw [show 20*u.length+10=20*u.length+9+1 by omega,Nat.pow_succ 2 (20*u.length+9)] at p
    omega
  change 0<body (Queue.Binary.emit program (index u.length) true)
  rw [emit];decide

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
