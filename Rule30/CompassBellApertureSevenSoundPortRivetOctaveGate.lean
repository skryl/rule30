import Rule30.CompassBellApertureSevenSoundPortRivetOctaveStock

/-! The first command of each generated block either appends
four zeros or appends nothing. The trailing one then writes
the sentinel behind all those zeros. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Octave
open Compass.Pulse (Word)
open Flare.Focus.Path (plus)

variable {r : Nat}

theorem freshStep (d : Bool) (v : Word) (l : r<8) :
    iterateSource CTS.next (cfg 0 (fresh bits d++v)) r=cfg r (gate bits d d v r) := by
  rcases show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 by omega with
    e|e|e|e|e|e|e|e <;> rw [e] <;> cases d <;> first | rfl |
      simp [iterateSource,CTS.next,program,cfg,gate,fresh,spent,bits,List.append_assoc] <;> rfl

theorem freshDone (d : Bool) (v : Word) :
    iterateSource CTS.next (cfg 0 (fresh bits d++v)) 8=cfg 0 (v++spent bits d) := by
  cases d <;> simp [iterateSource,CTS.next,program,cfg,fresh,spent,bits,List.append_assoc] <;> rfl

theorem freshMany (w v : Word) :
    iterateSource CTS.next (cfg 0 (w.flatMap (fresh bits)++v)) (8*w.length)=
      cfg 0 (v++w.flatMap (spent bits)) := by
  induction w generalizing v with
  | nil => simp [iterateSource]
  | cons d w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,plus,List.flatMap_cons,
      List.append_assoc,freshDone,List.append_assoc,ih]
    simp [List.append_assoc]

theorem freshAt (u v : Word) :
    current (u++v) (start (u++v).length+8*u.length)=
      cfg 0 (second bits v++u.flatMap (spent bits)) := by
  rw [add,generated,show second bits (u++v)=u.flatMap (fresh bits)++second bits v by
    simp [second,List.append_assoc],freshMany]

theorem freshInside (u v : Word) (d : Bool) (l : r<8) :
    current (u++d::v) (start (u++d::v).length+8*u.length+r)=
      cfg r (gate bits d d (second bits v++u.flatMap (spent bits)) r) := by
  rw [add,freshAt,show second bits (d::v)++u.flatMap (spent bits)=
    fresh bits d++(second bits v++u.flatMap (spent bits)) by simp [second,List.append_assoc]]
  exact freshStep _ _ l

theorem rear (w : Word) :
    current w (start w.length+8*w.length)=cfg 0 (tail bits++w.flatMap (spent bits)) ∧
    current w (start w.length+8*w.length+1)=cfg 1 (true::w.flatMap (spent bits)) ∧
    current w (batch w.length)=cfg 2 (third bits w) := by
  have q := freshAt w []
  rw [List.append_nil] at q
  rw [batch,add _ _ 1,add _ _ 2,q]
  exact ⟨rfl,rfl,rfl⟩

theorem zeros (w : Word) :
    w.flatMap (spent bits)=List.replicate (count w) false := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [List.flatMap_cons,ih]
    cases d
    · simp [spent,count]
    rw [show count (true::w)=count w+4 by simp [count,List.count_cons];omega]
    rfl

end Octave

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
