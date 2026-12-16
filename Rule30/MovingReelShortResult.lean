import Rule30.MovingReelShortStamp

/-! Both small literals are exact at all ordinary start times. -/
namespace Rule30.MovingReel
namespace Retry
namespace Short
open ForwardLoom.Braid.Bell110Dock.Cert
open ForwardLoom.Braid.Bell110Dock.Cert renaming control → programRow
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has agree evolve)
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control

variable {x : Row} {i : Retry} {t u : Nat} {s : Register}

theorem spatial (h : Operating x u i) (p : Prelude x u) (t : Nat) :
    token.fires (run x t) ↔ seen u i t := by
  constructor
  · exact fun b => (timing h p t).mp (sound b)
  rintro ⟨k,rfl,e⟩
  rw [moment,Nat.add_assoc,run_add]
  exact emitted (h.each k) e

theorem formula (u t : Nat) (v : Bool) :
    seen u (Retry.initial v) t ↔ v=false ∧ ∃k,t=u+14952+26734*k := by
  constructor
  · rintro ⟨k,rfl,h⟩
    rw [phase.initial] at h
    cases v
    · refine ⟨rfl,k/2,?_⟩
      have a : k%2≠0 := by intro e;simp [e] at h
      unfold moment speed;omega
    simp at h
  rintro ⟨rfl,k,rfl⟩
  refine ⟨2*k+1,by unfold moment speed;omega,?_⟩
  rw [phase.initial]
  simp [show (2*k+1)%2=1 by omega]

theorem localResult (h : Born x s) (t : Nat) :
    let event := ∃k,t=14993+26734*k
    (token.fires (run x t) ↔ run x 14 13=false ∧ event) ∧
      (hit x t ↔ run x 14 13=false ∧ event) := by
  rw [h.contact,spatial h.operates (bornEarly h),timing h.operates (bornEarly h),formula]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem remoteResult (d : Dock) (l : 102≤d.m) (v : Bool) (t : Nat) :
    let event := ∃k,t=lead (d.time+24) d.m+14969+26734*k
    let x := d.initialRow v
    (token.fires (run x t) ↔ run x d.time d.pin=false ∧ event) ∧
      (hit x t ↔ run x d.time d.pin=false ∧ event) := by
  have h := (d.passage v).operates d.even
  have p := onWay (d.passage v) l
  dsimp only
  rw [d.contact,spatial h p,timing h p,formula,
    show lead (d.time+24) d.m+17+14952=lead (d.time+24) d.m+14969 by omega]
  exact ⟨Iff.rfl,Iff.rfl⟩

open Bridge (dock runup)

theorem far (n : Nat) : 102≤(dock n).m := by
  change 102≤Bridge.length n
  unfold Bridge.length;omega

theorem bridge (n : Nat) (v : Bool) (t : Nat) :
    let event := ∃k,t=runup n+14969+26734*k
    (token.fires (run (Bridge.row n v) t) ↔ v=false ∧ event) ∧
      (hit (Bridge.row n v) t ↔ v=false ∧ event) := by
  have a := remoteResult _ (far n) v t
  dsimp only at a
  rw [Dock.contact] at a
  exact a

theorem exactSignal (n : Nat) (v : Bool) :
    (token.eventually (Bridge.row n v) ↔ Halts CTS.next CTS.halted (Bridge.first n v)) ∧
    (token.eventually (Bridge.row n v) ↔ Halts CTS.next Copper.Flag.detected (Bridge.first n v)) ∧
    ((∃t,hit (Bridge.row n v) t) ↔ Halts CTS.next CTS.halted (Bridge.first n v)) := by
  obtain ⟨a,b,c⟩ := Bridge.exactSignal n v
  rw [Bridge.row,Dock.contact] at c
  have u : token.eventually (Bridge.row n v) ↔ lamp.eventually (Bridge.row n v) := by
    apply Iff.trans _ c.symm
    constructor
    · rintro ⟨t,w⟩
      exact ((bridge n v t).1.mp w).1
    exact fun g => ⟨_,(bridge n v _).1.mpr ⟨g,0,rfl⟩⟩
  have h : (∃t,hit (Bridge.row n v) t) ↔ token.eventually (Bridge.row n v) :=
    exists_congr fun t => (bridge n v t).2.trans (bridge n v t).1.symm
  exact ⟨u.trans a,u.trans b,h.trans (u.trans a)⟩

end Short
end Retry
end Rule30.MovingReel
