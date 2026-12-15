import Rule30.CompassBellSyncTimer

/-!
A synchronized pass from the first delayed row s0. Keep the
timer moving up to 32H, move down until the next record 64H
and then up to its first zero. The landing row is 64H+s0.
All probes and all timer changes use the current diagram row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Sync
open Plan (Target)
open Pulse (Word)
open HeadPilot (q live)
open Duet (Slot slot)

variable {p : Target} {r z j k n c m t : Nat} {w : Word}

def Pass (z v n : Nat) (a : Slot p) (x : Row) (s : Nat) (e : Slot p) :=
  ∃ t, Lead z v a x t e ∧ ∃ u, roll (q.after x t) n u ∧ s=t+u

theorem milestone (z k t : Nat) (h : 0<c) (f : Queue.Half.clock c n=m) :
    roll (live (Heads.edge z k*c)) n t ↔ Heads.edge z k*c+t=Heads.edge z k*m := by
  rw [span _ _ _ _ _ h,f]

theorem pass (p : Target) (z j : Nat) (w : Word) (o : Offset z (j+w.length) r)
    (b : r+Heads.edge z (j+w.length)=Heads.edge z (j+w.length)*c)
    (h : 0<c) (f : Queue.Half.clock c n=m) (t : Nat) (e : Slot p) :
    Pass z (r%13) n (slot p j) (live (r+age p z j w)) t e ↔
      r+age p z j w+t=Heads.edge z (j+w.length)*m ∧ e=slot p (j+w.length) := by
  let H := Heads.edge z (j+w.length)
  let s := age p z j w
  have v : s≤H := ageEnd ..
  have hle : c≤m := by rw [←f,←Queue.Half.elapsed];omega
  have z' : H*c≤H*m := Nat.mul_le_mul_left H hle
  have y (u : Nat) (d : s+u=H) (i : Nat) :
      roll (q.after (live (r+s)) u) n i ↔ H*c+i=H*m := by
    rw [Ring.advance,Nat.add_assoc,d,show r+H=H*c from b]
    exact milestone _ _ _ h f
  constructor
  · rintro ⟨u,g,i,l,rfl⟩
    obtain ⟨d,k⟩ := (lead _ _ _ _ o _ _).mp g
    have := (y u d i).mp l
    exact ⟨by unfold H s at *;omega,k⟩
  rintro ⟨g,k⟩
  have d : s+(H-s)=H := by omega
  refine ⟨H-s,(lead _ _ _ _ o _ _).mpr ⟨d,k⟩,H*m-H*c,
    (y _ d _).mpr (by omega),?_⟩
  unfold H s at *
  omega

structure Desk (p : Target) where
  row : Row
  tail : Slot p

def desk (p : Target) (z j : Nat) (w : Word) : Desk p :=
  ⟨rowAt p z j w,slot p (j+w.length)⟩

def Begin (z : Nat) (x : Row) (d : Desk p) :=
  ∃ t, Pass z 0 5 (slot p 0) x t d.tail ∧
  ∃ u, roll (q.after x t) 1 u ∧
    Land (q.after x (t+u))
      (sweep true (q.after x t) (sweep false x (place 0) t) u) d.row

def Setup (z : Nat) (x : Row) (d : Desk p) := Begin z (q.after x 1) d

theorem warm (p : Target) (z : Nat) (w : Word) (t : Nat) (e : Slot p) :
    Pass z 0 5 (slot p 0) (live (age p z 0 w)) t e ↔
      age p z 0 w+t=Heads.edge z (0+w.length)*32 ∧ e=slot p (0+w.length) := by
  have g := pass p z 0 w (r:=0) (.inl rfl)
    (c:=1) (by omega) (by decide) milestones.1 t e
  simpa only [Nat.zero_add,Nat.zero_mod] using g

theorem setup (p : Target) (z : Nat) (w : Word) (d : Desk p) :
    Setup z ((code p z).row w) d ↔ d=desk p z 0 w := by
  rw [Setup,Duet.init]
  let H := Heads.edge z (0+w.length)
  let s := age p z 0 w
  have small : s≤H := ageEnd ..
  have start (t : Nat) (a : s+t=H*32) :
      (∃ u, roll (q.after (live s) t) 1 u ∧ Land (q.after (live s) (t+u))
        (sweep true (q.after (live s) t) (sweep false (live s) (place 0) t) u) d.row) ↔
      d.row=rowAt p z 0 w := by
    have eq (u : Nat) : roll (q.after (live s) t) 1 u ↔ u=H*32 := by
      rw [Ring.advance,a]
      exact (milestone z (0+w.length) u (by decide : 0<32) milestones.2.1).trans (by omega)
    simp only [eq,exists_eq_left]
    simp only [Ring.advance,swept,Bool.false_eq_true,ite_false,
      Int.zero_add,ite_true]
    rw [show (t:Int)-↑(H*32:Nat)= -(s:Int) by omega,landed,
      show s+(t+H*32)+s=H*64+s by omega]
    rfl
  constructor
  · rintro ⟨t,g,v⟩
    obtain ⟨e,f⟩ := (warm ..).mp g
    have y := (start _ e).mp v
    cases d
    simp_all only [desk]
  intro f
  have e : s+(H*32-s)=H*32 := by omega
  refine ⟨H*32-s, (warm p z w _ d.tail).mpr ⟨e,?_⟩,(start _ e).mpr ?_⟩
  · simp only [f,desk]
  simp only [f,desk]

end Rule30.Rotor.Front.Pair.Compass.Bell.Sync
