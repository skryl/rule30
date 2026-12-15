import Rule30.DoubleRelayJoint

/-!
A second response to the signed output. Every alignment has a raw
receiver whose toggle copies the signed write. When the tap has odd
distance, that receiver gets the value two ticks after A was written,
including a possible intervention on that output alone.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint
open Ruler Packet Plan.Packed

def C (u : Row) := u (-2)
def receiver (x : Row) (d : Bool) := if d then C x else B x
def delivered (x : Row) (d : Bool) :=
  if d then C (frame x 4) else B (frame x 3)
def copied (x : Row) (d : Bool) := receiver x d ^^ delivered x d
def earlier (x : Row) (d : Bool) := if d then C x else B (frame x 1)
def branch (x : Row) (d : Bool) := earlier x d ^^ delivered x d

private theorem table (q a b c : Bool) (v : Fin 2) :
    let w := join 1 3 (c.toNat+2*b.toNat+4*a.toNat) (join 1 5 (packLead q) v.val)
    (evolve w 4).testBit 0=(c ^^ (a ^^ q)) ∧
    (evolve (evolve w 2 ^^^ (1 <<< 2)) 2).testBit 0=(!(c ^^ (a ^^ q))) := by
  have h : v=0 ∨ v=1 := by omega
  rcases h with rfl | rfl <;> cases q <;> cases a <;> cases b <;> cases c <;> constructor <;> rfl

variable {x : Row} {d q : Bool}

theorem late (h : Gate x true q) :
    C (frame x 4)=(C x ^^ A (output x true)) ∧
    C (frame (invert (output x true)) 2)=(!C (frame x 4)) := by
  have t : Has x (-2) 3 ((C x).toNat+2*(B x).toNat+4*(A x).toNat) := by
    intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl
    · change _=C x
      cases A x <;> cases B x <;> cases C x <;> rfl
    · change _=B x
      cases A x <;> cases B x <;> cases C x <;> rfl
    change _=A x
    cases A x <;> cases B x <;> cases C x <;> rfl
  let v : Fin 2 := ⟨(x 6).toNat,by have := Bool.toNat_le (x 6);omega⟩
  have more : Has x 6 1 v.val := by
    intro i hi
    rw [show i=0 by omega]
    change (x 6).toNat.testBit 0=x 6
    cases x 6 <;> rfl
  let u := join 1 3 ((C x).toNat+2*(B x).toNat+4*(A x).toNat) (join 1 5 (packLead q) v.val)
  have low : Has x (-2) 9 u := t.append (Has.append h more)
  have p : Has (output x true) (-2) 5 (evolve u 2) := by
    intro i hi
    rw [(low.after (m:=5) 2 (by decide)) i hi,output,show delay true=2 by decide,frame]
    congr 1;omega
  have used : Has (invert (output x true)) (-2) 5 (evolve u 2 ^^^ (1 <<< 2)) :=
    Recurrent.changed p 2
  obtain ⟨a,b⟩ := table q (A x) (B x) (C x) v
  have g : C (frame x 4)=(C x ^^ (A x ^^ q)) :=
    ((low.after (m:=1) 4 (by decide)) 0 (by decide)).symm.trans a
  rw [h.act.1,g]
  exact ⟨rfl,((used.after (m:=1) 2 (by decide)) 0 (by decide)).symm.trans b⟩

theorem copy (h : Gate x d q) :
    copied x d=A (output x d) ∧ branch x d=(A x ^^ !d ^^ q) := by
  cases d
  · have v : B (frame x 3)=(B x ^^ (A x ^^ q)) := h.act.2
    have u : x 1=true := (h 0 (by decide)).symm.trans (by cases q <;> rfl)
    have z : B (frame x 1)=(!B x) := by
      change localRule (B x) (A x) (x 1)=_
      simp [localRule,u]
    rw [copied,branch,h.act.1]
    simp only [receiver,delivered,earlier,Bool.false_eq_true,if_false,v,z]
    cases A x <;> cases B x <;> cases q <;> decide
  rw [copied,branch]
  simp only [receiver,delivered,earlier,if_true,(late h).1,h.act.1]
  cases A x <;> cases C x <;> cases q <;> decide

theorem exchange (h : Gate x d q) :
    earlier (flip x d) d=earlier x d ∧ branch (flip x d) d=(!branch x d) := by
  have a : A (flip x d)=A x := by
    rw [A,flip,Recurrent.toggle,if_neg (by unfold port;omega)];rfl
  have b : earlier (flip x d) d=earlier x d := by cases d <;> rfl
  rw [(copy h.flipped).2,(copy h).2,a,b]
  constructor
  · rfl
  cases A x <;> cases d <;> cases q <;> rfl

end Rule30.Two.SignedRelay.Restore.Orbit.Joint
