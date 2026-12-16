import Rule30.WatchHeadCanalHarborGhost

import Rule30.QuickLibrarySteerAlarm
import Rule30.QuickLibrarySteerBack

/-! A common 33-cell steering port. Its two contacts are B at j
and A at j+2. Beyond j+11 the eastern continuation is unrestricted.
Every choice launches a persistent direction on the same plate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
open Quick.Seven.Library
open Packet (Has agree)
open Plan.Packed (join)

def pad := 0xc6a13b46
def pins (a b : Bool) := 0xcf8+4*a.toNat+b.toNat

structure Ready (x : Row) (j : Int) (a b : Bool) : Prop where
  lower : ∀i<j-33,x i=Steer.wall (j+54) i
  patch : Has x (j-33) 33 pad
  east : Has x j 12 (pins a b)

def lag (a b : Bool) : Nat := if b then 2 else if a then 24 else 155
def shift (a b : Bool) : Int := if b then -33 else if a then -31 else -44
def kept (a b : Bool) : Nat := if b then 308 else if a then 288 else 144

def before := 0x27f03e9c0c21730b398ecce7693b9c97e473f81f4e0610b9859cc76673b49dce4bf239fc0fa703

def after (a b : Bool) : Nat :=
  if b then 0x30b398ecce7693b9c97e473f81f4e0610b9859cc76673b49dce4bf239fc0fa703085cc2ce63b3
  else if a then 0x30b398ecce7693b9c97e473f81f4e0610b9859cc76673b49dce4bf239fc0fa703085cc2c
  else 0x30b398ecce7693b9c97e473f81f4e0610b98

def plan (a b : Bool) : List (Nat × Nat) :=
  if b then [(2,341)]
  else if a then [(6,348),(12,330),(6,323)]
  else [(4,350),(7,342),(8,332),(13,313),(9,302),(8,293),(11,277),(8,267),
        (9,256),(6,250),(10,236),(9,224),(12,206),(11,191),(11,176),(13,157),(6,149)]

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

variable (a b : Bool)

set_option maxRecDepth 22000
set_option maxHeartbeats 14000000
set_option Elab.async false

theorem checked :
    valid (kept a b+Steer.width (a || b)) (join 1 (kept a b) (after a b) (Steer.body (a || b)))
      (310+(33+12)) (join 1 310 before (join 1 33 pad (pins a b))) (lag a b) (plan a b)=true := by
  cases a <;> cases b <;> decide +kernel

theorem earlier :
    ∀i : Fin 310, before.testBit i.val=Steer.base (↑i.val-397) := by decide +kernel

theorem later : ∀i : Fin (kept a b), (after a b).testBit i.val=Steer.base (↑i.val-↑(kept a b)) := by
  cases a <;> cases b <;> decide +kernel


variable {x : Row} {j : Int} {a b : Bool}

private theorem aligns (j : Int) (a b : Bool) :
    Steer.wall (j+54+25*↑(lag a b))=Steer.wall (j+shift a b) := by
  funext i
  unfold Steer.wall Steer.base
  cases a <;> cases b <;> simp only [lag,shift,Bool.false_eq_true,↓reduceIte] <;>
    congr 2 <;> omega

theorem Ready.launch (h : Ready x j a b) :
    Steer.Present (run x (lag a b)) (j+shift a b) (a || b) := by
  have g : Packet.Has x (j-343) 310 before := by
    intro i hi
    rw [h.lower _ (by omega),Steer.wall,show j-343+↑i-(j+54)=↑i-397 by omega]
    exact earlier ⟨i,hi⟩
  have z := h.east
  rw [show j=j-33+↑(33:Nat) by omega] at z
  have p := h.patch.append z
  rw [show j-33=j-343+↑(310:Nat) by omega] at p
  have r := sound (g.append p) (checked a b)
  obtain ⟨lo,hi⟩ := r.split
  have ord : j-343+↑(lag a b)+↑(kept a b)=j+shift a b ∧ lag a b≤155 := by
    cases a <;> cases b <;> simp only [lag,shift,kept,Bool.false_eq_true,↓reduceIte] <;> omega
  rw [ord.1] at hi
  refine ⟨?_,hi⟩
  intro i l
  by_cases far : i<j-343+↑(lag a b)
  · have e : run x (lag a b) i=run (Steer.wall (j+54)) (lag a b) i :=
      light_cone (fun k _ _ => h.lower k (by omega))
    rw [e,Steer.run_wall,aligns]
  let k := (i-(j-343+↑(lag a b))).toNat
  have pos : j-343+↑(lag a b)+↑k=i := by unfold k;omega
  have hk : k<kept a b := by omega
  rw [←pos,←lo k hk,Steer.wall,
    show j-343+↑(lag a b)+↑k-(j+shift a b)=↑k-↑(kept a b) by omega]
  exact later a b ⟨k,hk⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
