import Rule30.Quad.AmpPatch

/-!
After a diagnostic change the entire remaining program survives.
Replacing E at the active end controls every subsequent choice.
Each older pair retains its independent replacements and uses the
second one on every simultaneous return.
-/
namespace Rule30.Quad.Amp
open Ruler

variable {q u v : Bool} {w : List Op} {a k i m n : Nat} {y : Row}

theorem transmit (c : ∀ lo, Changes (frame (initial q w) (8*a+2)) y (cursor 0 a) u v lo)
    (e : a<k) :
    Machine (frame y (8*k-(8*a+2))) (cursor 0 k) (cue w q k ^^ v) (w.drop k) := by
  induction (show a+1≤k from e) with
  | refl =>
    have b := (start q w).run a
    have d := b.substitute (y:=y) (u:=u) (v:=v) (fun lo => by rw [←add];exact c _)
    rw [List.drop_drop] at d
    rw [show 8*(a+1)-(8*a+2)=6 by omega,
      show cursor 0 (a+1)=cursor 0 a-14 by unfold cursor;omega,cue]
    exact d
  | @step k le ih =>
    have z : a+1≤k := le
    have d := (ih z).next
    rw [List.drop_drop,←add] at d
    rw [show 8*k.succ-(8*a+2)=8*k-(8*a+2)+8 by omega,
      show cursor 0 k.succ=cursor 0 k-14 by unfold cursor;omega,cue]
    rw [show (head (w.drop k)).next (cue w q k ^^ v)=
        ((instr w k).next (cue w q k) ^^ v) by
      simp [instr,Op.next,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]] at d
    exact d

theorem future (q : Bool) (w : List Op) (U V : Nat → Bool) (e : level n<k) :
    Machine (frame (edited q w U V n) (8*k-(epoch n+2)))
      (cursor 0 k) (cue w q k ^^ V n) (w.drop k) :=
  transmit (u:=U n) (patch_last _ _ _ n) e

/-- Changes at every old location are retained. Each second member
is read again six ticks after the return to the written phase. -/
theorem retained (q : Bool) (w : List Op) (U V : Nat → Bool) (h : i≤n) (e : n≤m) :
    let z := frame (edited q w U V n) (epoch m-epoch n)
    let g := record w i
    let b := signal w q i
    z (slot i-2)=(g.d ^^ !b ^^ U i) ∧ z (slot i-4)=(g.e ^^ b ^^ V i) ∧
    Ready (frame z 6) (slot i-14) (z (slot i-4) ^^ g.z) (receiver w i) := by
  have a := archive q w h
  have d := slot_order h
  have z := reset (edited_cap q w U V n).fixed e
  have c : Changes (frame (frame (initial q w) (epoch n)) 2)
      (frame (edited q w U V n) (epoch m-epoch n)) (slot i) (U i) (V i) (slot i-18) := by
    intro k l r
    rw [z _ (by omega),←add]
    exact patch_record _ U V h _ l r
  have p := a.armed.correct (u:=U i) (v:=V i) (y:=frame (edited q w U V n) (epoch m-epoch n))
    (fun _ l r => c _ (by omega) r)
  exact ⟨p.1,p.2,a.receive c⟩

/-- At every later epoch, each newly reached pair has both original
operands and exactly the command modified by the active replacement. -/
theorem extended (q : Bool) (w : List Op) (U V : Nat → Bool) (h : n<i) (e : i≤m) :
    Station (frame (edited q w U V n) (epoch m-(epoch n+2))) (slot i)
      (signal w q i ^^ V n) (record w i) (receiver w i) := by
  have a := (future q w U V (level_lt h)).station
  rw [List.drop_drop] at a
  apply a.copy
  have b := replay (edited_cap q w U V n).fixed e (epoch i-(epoch n+2))
  have d := epoch_gap h
  have f := epoch_le e
  rw [show epoch m-epoch i+(epoch i-(epoch n+2))=epoch m-(epoch n+2) by omega] at b
  exact b

end Rule30.Quad.Amp
