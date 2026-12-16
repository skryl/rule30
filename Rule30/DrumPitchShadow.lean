import Rule30.DrumPitchShadowAddress

/-! A selected Pitch lamp crosses arbitrary blank slots at the true affine address on one ordinary orbit. Every intervening slot carries an independent physical marker three sites west of its suppressed pin. -/
namespace Rule30.DrumPitch.Carry.Shadow
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Penta

variable (p : Policy) (w : Delay) (q b : Bool) (tail : Row) (j : Nat)

theorem blanked {R : Nat} (h : 2≤R) (u : Nat) (l : u≤w j) :
    let x := row p w (depth R) q b tail
    let m := waitingAt (depth R) w j u
    Tern.pin x m=false ∧ hidden x m=(state p q b (j+1)).2 ∧
    Tern.holds x m (Tern.phase (state p q b (j+1)).1) ∧
    (∀i,i<15*R → Tern.pin x (m+i)=false) ∧
    (∀i,i<15*R → ∀r,i%5=Pitch.column r → Tern.lamp x (m+i)=false) := by
  have a := waiting p w (depth R) q b tail j u l
  refine ⟨a.1,a.2.1,a.2.2.1,fun i hi => a.2.2.2.1 _ (by unfold depth;omega),?_⟩
  intro i hi r e
  have z := a.2.2.2.2 (i/5) (by unfold depth;omega) r
  rw [show 5*(i/5)+col r=i by change 5*(i/5)+Pitch.column r=i;omega] at z
  exact z

theorem transfer {R N : Nat} (h : 2≤R) (i : Nat) (l : i<15*R)
    (e : i%5=Pitch.column (p j).1) (a : desired R N w j i) :
    let x := row p w (depth R) q b tail
    let m := source R w j i
    let v := Pitch.receive R N m
    Tern.pin x v=Tern.lamp x m ∧
    Tern.holds x v (Tern.phase (state p q b (j+1)).1) ∧
    (∀u,u≤w j → hidden x (waitingAt (depth R) w j u)=Tern.lamp x m) ∧
    (Tern.lamp x m=true →
      run (Tern.invert x m) (39*v-(39*m+8)) (site v)=false ∧
      ∀u,u≤w j → let t := waitingAt (depth R) w j u
        run (perturb x t) (39*v-39*t) (site v)=false ∧
        phaseAt (afterEdit x t v) (Tern.phase (state p q b (j+1)).1)) := by
  obtain ⟨z,d⟩ := selected h w j i _ l e
  have f := link p w (depth R) q b tail j _ z
  dsimp only
  rw [← exactDate h a,← d]
  refine ⟨f.1,restored p w _ q b tail (j+1),f.2,?_⟩
  intro lit
  have y := lit
  rw [emits _ _ _ _ _ _ _ _ z,bit,Bool.and_eq_true,beq_iff_eq] at y
  have t : state p q b j=((p j).1,true) := Prod.ext y.2 y.1
  refine ⟨(lampFlip p w (depth R) q b tail j _ z true t).2,?_⟩
  intro u lu
  have w0 := storedFlip p w (depth R) q b tail j u lu (by rw [state,t];rfl)
  dsimp only at w0
  rw [f.1,lit] at w0
  exact w0

variable {Q : Type} {m : Counter.Program Q}

theorem child (c : Pitch.Code Q) (v : Triad.Token Q) (i N : Nat)
    (u : Pitch.scheduled m c v (p j).1 i)
    (a : desired c.size N w j i) :
    let x := row p w (depth c.size) q b tail
    let k := source c.size w j i
    let y := Pitch.receive c.size N k
    Tern.pin x y=Tern.lamp x k ∧
    Tern.lamp x k=bit (p j).1 (state p q b j).1 (state p q b j).2 ∧
    (Tern.lamp x k=true → run (Tern.invert x k) (39*y-(39*k+8)) (site y)=false) := by
  have z := transfer p w q b tail j c.large _ (schedule u).1 (schedule u).2 a
  obtain ⟨l,e⟩ := selected c.large w j i _ (schedule u).1 (schedule u).2
  refine ⟨z.1,?_,fun ht => (z.2.2.2 ht).1⟩
  rw [← e]
  exact emits _ _ _ _ _ _ _ _ l _

end Rule30.DrumPitch.Carry.Shadow
