import Rule30.CompassBellApertureSevenSoundPortDiagonal

/-! There is a single infinite past of a break. Its snapshots agree
on whole rows, including the eastern continuation. Far enough back
the entire past lies arbitrarily close to the undisturbed medium.
Actual sixteen-cell packets arrive from arbitrarily far east. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal.Compare (origin intact)
open Canal (Lower)

def film (m k i : Nat) := earlier m k i

noncomputable def past (k : Nat) : Row :=
  fun i => if i≤0 then Canal.Compare.base i else Diagonal.limit film k i.toNat

theorem approximate (a n : Nat) :
    ∃m≥n,∀k≤a,West (past k) (earlier m k) a := by
  obtain ⟨m,l,u⟩ := Diagonal.approximate film a (n+a)
  refine ⟨m,by omega,?_⟩
  intro k p i q
  rw [past]
  split
  · rename_i r
    obtain ⟨j,rfl⟩ : ∃j : Nat,i=0-↑j := ⟨(-i).toNat,by omega⟩
    have h : Lower Canal.Compare.base 0 0 := ordinaryWall.1.1
    rw [h,(history (m:=m) (k:=k) (by omega)).1.1]
  have g := u k p i.toNat (by omega)
  rw [film,show (↑i.toNat:Int)=i by omega] at g
  exact g

theorem depth (k : Nat) : Depth (past k) k := by
  obtain ⟨m,l,h⟩ := approximate (due k) k
  exact (history (m:=m) (k:=k) (by omega)).retain
    (h _ (by unfold due;omega)).symm

theorem complete (k : Nat) : run (past (k+1)) 13=past k := by
  funext i
  let a := i.toNat+13+k+1
  obtain ⟨m,l,h⟩ := approximate a k
  rw [(h (k+1) (by unfold a;omega)).move 13 _ (by unfold a;omega),link (by omega),
    h k (by unfold a;omega) _ (by unfold a;omega)]

theorem entire (j k : Nat) : run (past (k+j)) (13*j)=past k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show k+(j+1)=k+j+1 by omega,show 13*(j+1)=13+13*j by omega,run_add,complete,ih]

theorem distinct {j k : Nat} (e : j<k) : ¬West (past j) (past k) (due j) := by
  intro h
  exact (depth k).2.2 _ (by omega : 24+13*j<24+13*k) ((depth j).retain h).2.1

theorem approaches {j k : Nat} (l : 4+129*j≤k) :
    West Canal.Compare.base (past k) (origin j) := by
  obtain ⟨m,p,d⟩ := approximate (k+533*j) k
  intro i u
  rw [d k (by omega) _ (by unfold origin at *;omega)]
  obtain ⟨n,rfl⟩ : ∃n : Nat,i=origin j-↑n := ⟨(origin j-i).toNat,by omega⟩
  rw [intact,upstream l (by omega)]

theorem train (j : Nat) :
    Canal.Pulse (run (past (4+129*j)) 76) (origin j) := by
  obtain ⟨m,p,d⟩ := approximate (533*j+92) j
  exact (passing p).copy (((d (4+129*j) (by omega)).symm.move 76).trim
    (by unfold origin;omega))

def Ready (x : Row) := Lower x 0 4 ∧ Front x
noncomputable def opening (k : Nat) := run (past k) 17

theorem working (k : Nat) : Ready (opening k) := (initial (depth k).1).2

theorem endTrial : passes (opening 0)=false ∧ Fired (opening 0) := by
  have h : passes (opening 0)=false := (depth 0).decision.2
  exact ⟨h,localTest (working 0).1 (working 0).2 h⟩

theorem earlierTrial (k : Nat) :
    passes (opening (k+1))=true ∧ run (opening (k+1)) 13=opening k := by
  refine ⟨(depth (k+1)).decision.1 0 (by omega),?_⟩
  rw [opening,←run_add,show 17+13=13+17 by decide,run_add,complete,opening]

theorem infinitePast :
    ∃f : Nat → Row,(∀k,Ready (f k)) ∧ passes (f 0)=false ∧ Fired (f 0) ∧
      ∀k,passes (f (k+1))=true ∧ run (f (k+1)) 13=f k :=
  ⟨opening,working,endTrial.1,endTrial.2,earlierTrial⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port
