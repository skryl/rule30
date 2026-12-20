import Rule30.GridRevisitPhaseForkWakeShieldNear

/-! Move the detector proof from the incoming clock to the
stationary READ window, with no timing condition on the observer. -/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield
open HiddenFollow.Phase HiddenTile
open Ruler (frame)
open LampStop.Borrow.Toggle (Probe.marker)
open LampStop.Borrow.Toggle
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option exponentiation.threshold 4096

open LampStop.Octave.Half.Band (Idle)
open Subtract.Delay.Hold.Epoch
open Subtract.Delay.Hold.Dense (mark)
variable {x y : Row} {j i : Int} {p t u n m k s : Nat} {c : Bool}

variable {d b : Bool}

theorem past
    (g : Idle (Switch.before t) x (-4-↑t) t)
    (h : ∀i,i< -4 → run x t i=Switch.initial d y i)
    (a : s+u=t) (v : u≤30) :
    Strip (frame x s) (-40-↑t) 36 (nearWord d (31-u)) := by
  induction u generalizing s with
  | zero =>
    rw [Nat.add_zero] at a
    subst s
    rw [Nat.sub_zero,(recheck d).1]
    intro i f
    rw [frame,show -40-↑t+↑i+↑t= -40+↑i by omega]
    exact Switch.loaded h i f
  | succ u ih =>
    obtain ⟨q,e,z⟩ := (g s (by omega)).small
    rw [Switch.before,Table.clock,show ((68-(t+43)%68)%68+s)%68=
      (62+(31-(u+1)))%68 by omega,←Table.clock] at z
    have chk := (recheck d).2 ⟨31-(u+1),by omega⟩
    apply pull (w:=q.val) _ _ chk.1
    · rw [show (-40-↑t:Int)+36= -4-↑t by omega]
      exact e
    have p := ih (s:=s+1) (by omega) (by omega)
    have n := chk.2.1 q z
    dsimp only at n
    rw [show 31-(u+1)+1=31-u by omega] at n
    intro i f
    rw [p i f,←n,Nat.testBit_mod_two_pow,decide_eq_true f,Bool.true_and]

theorem near
    (g : Idle (Switch.before t) x (-4-↑t) t)
    (h : ∀i,i< -4 → run x t i=Switch.initial d y i)
    (a : s+31≥t) (v : s≤t) : ¬Probe.detector.fires (run x s) := by
  rw [Probe.fires]
  intro e
  by_cases f : s+31=t
  · obtain ⟨q,u,z⟩ := (g s (by omega)).small
    rw [Switch.before,Table.clock,show ((68-(t+43)%68)%68+s)%68=62 by omega] at z
    have r := (by decide : ∀q : Fin 4,eff q.val=Table.clock 62 →
      q.val.testBit 0=true) q z
    have y := u 0 (by decide)
    rw [frame,show (-4-↑t+↑(0:Nat)+↑s:Int)= -35 by omega,r] at y
    have m := e ⟨1,by decide⟩
    change run x s (-36+↑(1:Nat))=Probe.marker.testBit 1 at m
    rw [show (-36+↑(1:Nat):Int)= -35 by decide,show Probe.marker.testBit 1=false by decide,y] at m
    contradiction
  let m := 31-(t-s)
  have z := past g h (u:=t-s) (by omega : s+(t-s)=t) (by omega)
  by_cases o : s=t
  · have miss := nearGate d false false ⟨0,by decide⟩
    apply miss
    intro i _
    have w := Switch.loaded h (4+i.val) (by omega)
    rw [show (-40+↑(4+i.val):Int)= -36+↑i.val by omega,←o,e] at w
    exact w.symm
  exact (recheck d).2 ⟨m,by unfold m;omega⟩ |>.2.2 (by unfold m;dsimp;omega) (by
    intro i b
    dsimp only [m] at b ⊢
    have q := z (35-(31-(t-s))+i.val) (by omega)
    rw [frame,show (-40-↑t+↑(35-(31-(t-s))+i.val:Nat)+↑s:Int)= -36+↑i.val by omega,e] at q
    exact q.symm)

theorem bridge (h : ∀i,i< -4 → x i=Switch.initial d y i)
    (g : Idle (Switch.drive b c) x (-4) 17) (l : s<17) :
    ¬Probe.detector.fires (run x s) := by
  rw [Probe.fires]
  intro e
  apply nearGate d b c ⟨s,l⟩
  intro i u
  dsimp only at u ⊢
  have z := Switch.fly h g s (by omega) (4+i.val-s) (by omega)
  rw [frame,show (-40+↑(4+i.val-s:Nat)+↑s:Int)= -36+↑i.val by omega,e] at z
  exact z.symm

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield
