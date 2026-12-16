import Rule30.QueueVetoSerialLimit

/-! Periodic western exterior is equivalent to actual stabilization
of the serial construction. The implication from exterior uses
explicit period bounds on each finite installation. -/
namespace Rule30.QueueVeto.Serial
open Rotor.Front.Pair.Compass.Queue (Fast.Clock)
open HiddenTile.Ivy.Fifo (Word line)
open Penta.Veil (rank period readAt)
open Penta.Chorus (place deadline Slot mount)
open TagRelay.Apex.Beacon.Long (test count)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
open HiddenTile.Birch (Exterior)

def Western (x : Row) := ∃u r,0<r ∧ Exterior x u r

theorem jump {x : Row} {u p : Nat} (e : Exterior x u p) (k : Nat)
    (h : u≤k) (n : Nat) : x (-1-↑(k+n*p))=x (-1-↑k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    refine Eq.trans ?_ ih
    have z := e (k+n*p-u)
    rwa [Nat.add_sub_cancel' (by omega : u≤k+n*p)] at z

theorem identify {x y : Row} {u v p q B L : Nat} (f : Exterior x u p) (g : Exterior y v q)
    (hp : 0<p) (hq : 0<q) (a : u+p≤B) (b : v+q≤B)
    (s : B+B*B≤L) (e : Preserves x y L) : x=y := by
  have r : 0<p*q := Nat.mul_pos hp hq
  have c : p*q≤B*B := Nat.mul_le_mul (by omega) (by omega)
  have t (k : Nat) : x (-1-↑k)=y (-1-↑k) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases w : k<B+p*q
      · exact e _ (by omega)
      let i := k-p*q
      have h : i+p*q=k := by unfold i;omega
      have ix := jump f i (by omega) q
      have iy := jump g i (by omega) p
      rw [Nat.mul_comm q p,h] at ix
      rw [h] at iy
      exact ix.trans ((ih i (by omega)).trans iy.symm)
  funext j
  by_cases v : 0≤j
  · exact e _ (by omega)
  have z := t (-1-j).toNat
  rwa [show -1-↑((-1-j).toNat)=j by omega] at z

namespace Setup

variable (a : Setup)

theorem wide (i : Nat) :
    i≤radius (a.handoff (a.stage i)) ∧
    radius (a.handoff (a.stage i))+radius (a.handoff (a.stage i))*radius (a.handoff (a.stage i))
      ≤(a.stage (i+1)).limit := by
  constructor
  · have z := a.calendar i
    have g := Nat.lt_two_pow_self (n:=2*(a.handoff (a.stage i)+1+1034844+2097152))
    unfold radius
    unfold handoff at *
    unfold startAt at z
    omega
  rw [stage]
  unfold next retain handoff
  dsimp only
  omega

theorem bound (i : Nat) :
    ∃u r,0<r ∧ u+r≤radius (a.handoff (a.stage i)) ∧
      Exterior (a.stage (i+1)).deck.x u r := a.tail _

theorem periodic :
    Western a.ocean ↔ ∃n,∀i≥n,(a.stage (i+1)).deck.x=a.ocean := by
  constructor
  · rintro ⟨u,p,h,f⟩
    refine ⟨u+p,?_⟩
    intro i l
    obtain ⟨v,q,k,b,g⟩ := a.bound i
    exact (identify f g h k (Nat.le_trans l (a.wide i).1) b (a.wide i).2 (a.stable _)).symm
  rintro ⟨n,g⟩
  obtain ⟨u,r,h,_,v⟩ := a.bound n
  rw [g n (Nat.le_refl _)] at v
  exact ⟨u,r,h,v⟩

end Setup

end Rule30.QueueVeto.Serial
