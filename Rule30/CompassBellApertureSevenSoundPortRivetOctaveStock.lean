import Rule30.CompassBellApertureSevenSoundPortRivetOctave

/-! One-hot writes from the original tape. The final sixteen
commands append the two-symbol trailer. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Octave
open Compass.Pulse (Word)
open Flare.Focus.Path (plus)

variable {w : Word} {i r : Nat}

theorem stockStep (d : Bool) (v : Word) (l : r<8) :
    iterateSource CTS.next (cfg 0 (stock bits d++v)) r=cfg r (block bits d v r) := by
  rcases show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 by omega with
    e|e|e|e|e|e|e|e <;> rw [e] <;> cases d <;> first | rfl |
      simp [iterateSource,CTS.next,program,cfg,block,stock,writes,bits,List.append_assoc] <;> rfl

theorem stockDone (d : Bool) (v : Word) :
    iterateSource CTS.next (cfg 0 (stock bits d++v)) 8=cfg 0 (v++fresh bits d) := by
  cases d <;> simp [iterateSource,CTS.next,program,cfg,stock,bits,List.append_assoc] <;> rfl

theorem stockMany (w v : Word) :
    iterateSource CTS.next (cfg 0 (w.flatMap (stock bits)++v)) (8*w.length)=
      cfg 0 (v++w.flatMap (fresh bits)) := by
  induction w generalizing v with
  | nil => simp [iterateSource]
  | cons d w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,plus,List.flatMap_cons,
      List.append_assoc,stockDone,List.append_assoc,ih]
    simp [List.append_assoc]

theorem stockAt (u v : Word) :
    current (u++v) (8*u.length)=cfg 0 (input bits v++u.flatMap (fresh bits)) := by
  change iterateSource CTS.next (cfg 0 (input bits (u++v))) _=_
  rw [show input bits (u++v)=u.flatMap (stock bits)++input bits v by simp [input,List.append_assoc],
    stockMany]

theorem stockInside (u v : Word) (d : Bool) (l : r<8) :
    current (u++d::v) (8*u.length+r)=
      cfg r (block bits d (input bits v++u.flatMap (fresh bits)) r) := by
  rw [add,stockAt,show input bits (d::v)++u.flatMap (fresh bits)=
    stock bits d++(input bits v++u.flatMap (fresh bits)) by simp [input,List.append_assoc]]
  exact stockStep _ _ l

theorem trailer (w : Word) (l : r≤16) :
    current w (8*w.length+r)=cfg (r%8) (close bits (w.flatMap (fresh bits)) r) := by
  have q := stockAt w []
  rw [List.append_nil] at q
  rw [add,q,show input bits []=last bits from rfl]
  generalize w.flatMap (fresh bits)=v
  by_cases h : r<8
  · rcases show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 by omega with
      e|e|e|e|e|e|e|e <;> rw [e] <;> simp [iterateSource,CTS.next,program,cfg,close,last,bits,List.append_assoc] <;> rfl
  obtain ⟨j,rfl⟩ : ∃j : Nat,r=8+j := ⟨r-8,by omega⟩
  have a : iterateSource CTS.next (cfg 0 (last bits++v)) 8=
      cfg 0 ([false,true,false,false,false,false,false,false]++(v++[false])) := by
    simp [iterateSource,CTS.next,program,cfg,last,bits,List.append_assoc]
    rfl
  rw [plus,a]
  rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 by omega with
    e|e|e|e|e|e|e|e|e <;> rw [e] <;> first | rfl |
      simp [iterateSource,CTS.next,program,cfg,close,last,bits,List.append_assoc] <;> rfl

theorem generated (w : Word) : current w (start w.length)=cfg 0 (second bits w) := by
  rw [start,trailer _ (by decide),second]
  simp [close,last,tail,List.append_assoc]

end Octave

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
