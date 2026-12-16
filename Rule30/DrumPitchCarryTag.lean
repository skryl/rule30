import Rule30.DrumPitchCarryTrial

/-! Pitch timing and active child samples with both carry phases. Feedback reaches the following slot, which in general is earlier than the required child address. -/
namespace Rule30.DrumPitch.Carry
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta Two.Feedback

def depth (R : Nat) := 4*R-2

theorem pitchWidth (R : Nat) (h : 2≤R) : span (depth R)=Pitch.width R := by
  unfold span depth Pitch.width
  omega

theorem whenSlot (R : Nat) (h : 2≤R) (j : Nat) : due (depth R) j=Pitch.width R*j := by
  rw [due,pitchWidth R h]

theorem selected (R : Nat) (h : 2≤R) (j i : Nat) (r : Bool)
    (l : i<15*R) (e : i%5=Pitch.column r) :
    i/5≤depth R ∧ issue (depth R) j (i/5) r=Pitch.width R*j+i := by
  rw [issue,whenSlot R h,show col r=Pitch.column r from rfl]
  unfold depth
  constructor
  · omega
  congr 1
  omega

variable (p : Policy) (q b : Bool) (tail : Row) (j : Nat)

theorem storeAt (R : Nat) (h : 2≤R) :
    Tern.holds (row p (depth R) q b tail) (Pitch.width R*j+15*R)
      (Pitch.saved (state p q b j).1 (state p q b j).2) := by
  have u := saved p (depth R) q b tail j (15*R-1) (by unfold depth;omega)
  rw [whenSlot R h,show 15*R-1+1=15*R by omega,← Pitch.front,Pitch.store h] at u
  exact u

theorem tag (R : Nat) (h : 2≤R) (i : Nat) (r : Bool)
    (l : i<15*R) (e : i%5=Pitch.column r) :
    Tern.lamp (row p (depth R) q b tail) (Pitch.width R*j+i)=
      ((state p q b j).2 && decide ((state p q b j).1=r)) := by
  obtain ⟨a,d⟩ := selected R h j i r l e
  rw [← d,emits _ _ _ _ _ _ _ a,bit]
  rw [show ((state p q b j).1==r)=decide ((state p q b j).1=r) from
    (show ∀a b : Bool,(a==b)=decide (a=b) by decide) _ _]

theorem path (R : Nat) (h : 2≤R) (i : Nat) (l : i<15*R) (e : i%5=Pitch.column (p j).1) :
    let x := row p (depth R) q b tail
    let m := Pitch.width R*j+i
    let u := Pitch.width R*(j+1)
    Tern.pin x u=Tern.lamp x m ∧
    Tern.holds x u (Tern.phase (update (p j).2 (state p q b j).1 (Tern.pin x (Pitch.width R*j)))) ∧
    (Tern.lamp x m=true → ∀d,
      let v := Pitch.width R*(j+1+d)
      run (Tern.invert x m) (39*v-(39*m+8)) (site v)=false) := by
  obtain ⟨a,w⟩ := selected R h j i _ l e
  have u := feedback p (depth R) q b tail j _ a
  rw [w,whenSlot R h,whenSlot R h] at u
  refine ⟨u.1,u.2,?_⟩
  intro high d
  rw [tag _ _ _ _ _ _ h _ _ l e,Bool.and_eq_true,decide_eq_true_eq] at high
  have s : state p q b j=((p j).1,true) := Prod.ext high.2 high.1
  have z := extinguished p (depth R) q b tail j _ a s d
  rw [w,whenSlot R h] at z
  exact z

variable {Q : Type} {m : Counter.Program Q}

theorem schedule {c : Pitch.Code Q} {v : Triad.Token Q} {r : Bool} {i : Nat}
    (u : Pitch.scheduled m c v r i) : i<15*c.size ∧ i%5=Pitch.column r := by
  obtain ⟨k,a,l,rfl⟩ := u
  have e : k<(Triad.emit m r v).length := by
    apply Nat.lt_of_not_ge
    intro g
    rw [List.getElem?_eq_none g] at l
    contradiction
  have := Triad.limit m r v
  exact ⟨Pitch.bounded c r (show k<3 by omega) a,Pitch.aligned c r k a⟩

theorem exactPulse (c : Pitch.Code Q) (v : Triad.Token Q) (r : Bool) (i : Nat)
    (u : Pitch.scheduled m c v r i) :
    Tern.lamp (row p (depth c.size) q b tail) (Pitch.width c.size*j+i)=
      ((state p q b j).2 && decide ((state p q b j).1=r)) :=
  tag p q b tail j _ c.large _ _ (schedule u).1 (schedule u).2

theorem child (c : Pitch.Code Q) (v : Triad.Token Q) (i : Nat)
    (u : Pitch.scheduled m c v (p j).1 i) :
    let x := row p (depth c.size) q b tail
    let k := Pitch.width c.size*j+i
    let y := Pitch.width c.size*(j+1)
    Tern.pin x y=Tern.lamp x k ∧
    (Tern.lamp x k=true → run (Tern.invert x k) (39*y-(39*k+8)) (site y)=false) := by
  have z := path p q b tail j _ c.large _ (schedule u).1 (schedule u).2
  exact ⟨z.1,fun a => z.2.2 a 0⟩

end Rule30.DrumPitch.Carry
