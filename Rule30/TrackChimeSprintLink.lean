import Rule30.TrackChimeSprintRepeat

namespace Rule30.TrackChime.Sprint
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 2500000

/-! This contract refers only to requested aperture values. It
does not assume the incompatible full western transport strip. -/

open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track hiding frame
open DoubleRelay.Bobbin
open TagRelay.Apex.Beacon.Long (test count)

variable {P w : Word} {H : Prop} {n : Nat} (a : Cycle.Board P w)

def supplies :=
  ∀i j,j<2 → Octet.asked a.x (2*i+j) →
    (Octet.bit a.x (2*i+j)=true ↔ received a (Trio.date 0 i))

theorem supplied (h : Latch.Emitter P w H) (g : Octet.Armed a.x)
    (e : supplies a) :
    ∃z,Octet.agrees a.x z ∧ Trio.trace z 0=received a := by
  classical
  let z (i : Nat) := decide (received a (Trio.date 0 i))
  have s : Octet.repeated a.x z := by
    constructor
    · intro n l
      apply decide_eq_false
      rintro ⟨i,_,v⟩
      obtain ⟨m,f⟩ := grid a h i
      unfold Trio.date at f v
      omega
    intro i j l r
    exact Bool.eq_iff_iff.mpr ((e i j l r).trans decide_eq_true_iff.symm)
  refine ⟨z,Octet.enough g s,?_⟩
  funext t
  apply propext
  constructor
  · rintro ⟨i,v,rfl⟩
    exact of_decide_eq_true v
  rintro ⟨i,v,rfl⟩
  obtain ⟨m,p⟩ := grid a h i
  exact ⟨2*m,decide_eq_true ⟨i,v,p.symm⟩,p⟩

theorem conditional (h : Latch.Emitter P w H) (g : Octet.Armed a.x)
    (e : supplies a) (dense : Bool) :
    ((∃t,test count dense a.x t) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense a.x (4194304*m+16671)) ↔ H) := by
  obtain ⟨z,s,r⟩ := supplied a h g e
  rw [Octet.alarm g s,Octet.forever g s,r,detect a h]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem scriptAlarm (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (e : supplies (Octet.script q s)) (dense : Bool) :
    (∃t,test count dense (Octet.script q s).x t) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (conditional (Octet.script q s) (Latch.Script.correct q s) (Octet.liveBoard _ _) e dense).1

end Rule30.TrackChime.Sprint
