import Rule30.BobbinLaceMarkTrack

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
open HiddenTile.Ivy.Fifo (Word line)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
set_option Elab.async false

/-! Exact fourth-turn comparison at phase three. -/
open HiddenTile.Ivy.Fifo (table takeOne tick)

variable (u : Pairs)

theorem zeros {w v : Word} {t m : Nat} (k : Nat) (a : k≤m)
    (e : line source w t=List.replicate m false++v) :
    line source w (t+k)=List.replicate (m-k) false++v := by
  induction k generalizing t m with
  | zero => simpa using e
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [List.replicate_succ,List.cons_append] at e
      rw [show t+(k+1)=t+1+k by omega,Nat.succ_sub_succ]
      apply ih (by omega)
      rw [tick,e];rfl

theorem marker : line source (input u) (cursor u+4)=true::margin u := by
  exact zeros (t:=cursor u) (m:=4) (v:=true::margin u) 4 (by decide) (front u)

theorem arrived (h : same u) : line source (input u) (index u.length)=true::margin u := by
  have d := date u
  rw [(bound u).2.mpr h] at d
  rw [show index u.length=cursor u+4 by omega]
  exact marker u

theorem paid : line source (input u) (cursor u+5)=margin u++[false] := by
  have g : table source (cursor u+4)=[false] := by
    change birth (phase (cursor u+4))=_
    rw [show phase (cursor u+4)=3 by
      apply Fin.ext
      change (cursor u+4)%5=3
      have d := date u;unfold index at d;omega]
    rfl
  rw [show cursor u+5=cursor u+4+1 from rfl,tick,marker,g];rfl

theorem earlier (h : ¬same u) :
    line source (input u) (index u.length)=
    false::(List.replicate (20*(u.length-errors u)+8) false++(back u++[false])) := by
  have c := paid u
  rw [margin,List.append_assoc] at c
  have d := date u
  have b := (bound u).1
  have bad := mt (bound u).2.mp h
  have e := zeros (20*errors u-1) (by omega) c
  rw [show cursor u+5+(20*errors u-1)=index u.length by omega,
      show 20*u.length+8-(20*errors u-1)=20*(u.length-errors u)+8+1 by omega,
      List.replicate_succ,List.cons_append] at e
  exact e

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Mark
