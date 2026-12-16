import Rule30.WatchHeadCanalSoloCode

import Rule30.WatchHeadCanalTowChimeSpan

/-! The one-bit steering gate requires a single input at j
and leaves every cell strictly east of j completely free. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
namespace Gate
open Quick.Seven.Library
open Packet (Has agree)
open Plan.Packed (join)

def pad := 0x7b2ec0ce

structure Ready (x : Row) (j : Int) (b : Bool) : Prop where
  lower : ∀i<j-32,x i=Steer.wall (j+116) i
  patch : Has x (j-32) 32 pad
  cell : x j=b

def lag (b : Bool) : Nat := if b then 5 else 136
def shift (b : Bool) : Int := if b then -33 else -46
def kept (b : Bool) : Nat := if b then 266 else 122

def before := 0x9cc76673b49dce4bf239fc0fa703085cc2ce63b339da4ee725f91cfe07d381842e61

def after (b : Bool) : Nat :=
  if b then 0xc2ce63b339da4ee725f91cfe07d381842e616731d99ced277392fc8e7f03e9c0c2
  else 0xc2ce63b339da4ee725f91cfe07d381

def plan (b : Bool) : List (Nat × Nat) :=
  if b then [(5,298)]
  else [(3,301),(12,285),(14,265),(12,249),(11,234),(9,224),(15,202),
    (5,196),(9,185),(10,173),(4,169),(11,155),(2,153),(13,135),(6,127)]

private def valid (m z : Nat) : Nat → Nat → Nat → List (Nat × Nat) → Bool
  | n,x,t,[] => t==0 && decide (m≤n) && agree m x z
  | n,x,t,(r,k)::rest =>
    decide (r≤t) && Steer.Cone.test n x r k && valid m z k (Packet.evolve x r) (t-r) rest

private theorem sound {x : Row} {j : Int} {n u m z t : Nat} {p : List (Nat × Nat)}
    (h : Has x j n u) (v : valid m z n u t p=true) :
    Has (run x t) (j+↑t) m z := by
  induction p generalizing x j n u t with
  | nil =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at v
    rw [v.1.1]
    simpa [run] using h.replace v.1.2 v.2
  | cons q p ih =>
    obtain ⟨d,k⟩ := q
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
    have e := ih (Steer.Cone.sound h v.1.2) v.2
    rw [←run_add,Int.add_assoc,←Int.natCast_add,Nat.add_sub_of_le v.1.1] at e
    exact e


set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
set_option Elab.async false

theorem checked (b : Bool) :
    valid (kept b+Steer.width b) (join 1 (kept b) (after b) (Steer.body b))
      (272+(32+1)) (join 1 272 before (join 1 32 pad b.toNat)) (lag b) (plan b)=true := by
  cases b <;> decide +kernel

theorem earlier :
    ∀i : Fin 272, before.testBit i.val=Steer.base (↑i.val-420) := by decide +kernel

theorem later (b : Bool) : ∀i : Fin (kept b), (after b).testBit i.val=Steer.base (↑i.val-↑(kept b)) := by
  cases b <;> decide +kernel

theorem aligns (j : Int) (b : Bool) :
    Steer.wall (j+116+25*↑(lag b))=Steer.wall (j+shift b) := by
  funext i
  unfold Steer.wall Steer.base
  cases b <;> simp only [lag,shift,Bool.false_eq_true,↓reduceIte] <;> congr 2 <;> omega

variable {x : Row} {j : Int} {b : Bool}

theorem Ready.launch (h : Ready x j b) :
    Steer.Present (run x (lag b)) (j+shift b) (b) := by
  have g : Packet.Has x (j-304) 272 before := by
    intro i hi
    rw [h.lower _ (by omega),Steer.wall,show j-304+↑i-(j+116)=↑i-420 by omega]
    exact earlier ⟨i,hi⟩
  have z : Packet.Has x j 1 b.toNat := by
    intro i hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,h.cell]
    cases b <;> decide
  rw [show j=j-32+↑(32:Nat) by omega] at z
  have p := h.patch.append z
  rw [show j-32=j-304+↑(272:Nat) by omega] at p
  have r := sound (g.append p) (checked b)
  obtain ⟨lo,hi⟩ := r.split
  have ord : j-304+↑(lag b)+↑(kept b)=j+shift b ∧ lag b≤136 := by
    cases b <;> simp only [lag,shift,kept,Bool.false_eq_true,↓reduceIte] <;> omega
  rw [ord.1] at hi
  refine ⟨?_,hi⟩
  intro i l
  by_cases far : i<j-304+↑(lag b)
  · have e : run x (lag b) i=run (Steer.wall (j+116)) (lag b) i :=
      light_cone (fun k _ _ => h.lower k (by omega))
    rw [e,Steer.run_wall,aligns]
  let k := (i-(j-304+↑(lag b))).toNat
  have pos : j-304+↑(lag b)+↑k=i := by unfold k;omega
  have hk : k<kept b := by omega
  rw [←pos,←lo k hk,Steer.wall,
    show j-304+↑(lag b)+↑k-(j+shift b)=↑k-↑(kept b) by omega]
  exact later b ⟨k,hk⟩


end Gate
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
