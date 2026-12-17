import Rule30.TrackFlagSlateMotion

/-! The Duo pause and end tests apply even when the second
departure pause is omitted. Both outcomes stay inside the old
departure interval. -/
namespace Rule30.TrackFlag.Walk.Feed
open Rotor.Front.Pair.Compass
open Ruler (frame)
open Pulse (Word)
open Queue (panel)
open Glide (Starts)
set_option Elab.async false
set_option maxHeartbeats 2200000

def view (p : CTS.Program) (x : Row) (t : Nat) : Duo.Sight :=
  (run x t (path p t),run x t (path p t+1))

variable {p : CTS.Program} {t e : Nat} {x : Row} {r : Int}

theorem atRay (h : path p t=r+↑t) (x : Row) :
    view p x t=(frame x t r,frame x t (r+1)) := by
  rw [view,h,frame,frame,show r+↑t+1=r+1+↑t by omega]

theorem quietAt (h : path p t=r+↑t) (x : Row) :
    view p x t=Duo.blank ↔ quiet x t r := by
  rw [atRay h,quiet,Duo.blank,Prod.mk.injEq]

theorem sound (h : Duo.tag (view p x) t=true) : 0<t ∧ velocity p t=0 := by
  cases t with
  | zero => contradiction
  | succ t =>
    have g : 0<t+1 := Nat.succ_pos _
    refine ⟨g,?_⟩
    rcases moves (p:=p) g with v|v
    · exact v
    let r := path p t-↑t
    rw [velocity,Nat.add_sub_cancel] at v
    rw [Duo.tag,atRay (r:=r) (by unfold r;omega),atRay (r:=r) (by unfold r;omega),
      update,update,show r+1+1=r+2 by omega,Duo.noTag] at h
    contradiction

theorem barrier (g : 0<t) (a : view p x (t-1)=Duo.blank) (b : view p x t=Duo.tip)
    (c : view p x (t+1)=Duo.peak) : velocity p t=0 ∨ velocity p (t+1)=0 := by
  rcases moves (p:=p) g with v|v
  · exact .inl v
  rcases moves (p:=p) (by omega : 0<t+1) with z|z
  · exact .inr z
  let r := path p t-↑t
  have y : path p (t-1)=r+↑(t-1:Nat) := by unfold r velocity at *;omega
  have q : path p t=r+↑t := by unfold r;omega
  have u : path p (t+1)=r+↑(t+1:Nat) := by rw [velocity,Nat.add_sub_cancel] at z;unfold r;omega
  rw [atRay y] at a
  rw [atRay q] at b
  rw [atRay u] at c
  cases t with
  | zero => omega
  | succ t =>
    simp only [Nat.add_sub_cancel] at a
    simp only [update,show r+1+1=r+2 by omega,show r+2+1=r+1+2 by omega] at b c
    rw [show r+1+2+1=r+2+2 by omega] at c
    exact False.elim (Duo.reject _ _ _ _ _ _ a b c)

theorem incoming (g : 0<t) (h : path p t=r+↑t) (v : velocity p t=0) :
    Duo.tag (view p x) t=Duo.stopped (bit x (t-1) r 0 1,bit x (t-1) r 0 2)
      (bit x (t-1) r 1 0,bit x (t-1) r 1 1) := by
  unfold velocity at v
  cases t with
  | zero => omega
  | succ t =>
    rw [Nat.add_sub_cancel] at v
    simp only [Duo.tag,view,bit,frame,Nat.add_zero,Nat.add_sub_cancel]
    congr 3 <;> omega

theorem unlock (a : Starts p) (g : valid p e) (h : wins w e) :
    Duo.key (view p ((Queue.code p).row w)) (date p e)=true := by
  have y := age p e
  have f := through g (Nat.le_refl _) (by unfold finish;omega)
  rw [Duo.key,incoming (by omega) f (opening g)]
  apply Duo.cone2
  intro j l
  rw [bit,show date p e-3-1+2=date p e-2 by omega]
  apply filled a g h _ (by omega)
  unfold ray depth duration
  omega

theorem licensed (h : Duo.key (view p x) t=true) :
    ∃e,(valid p e ∧ t=date p e) ∨ (finish p e+4≤t ∧ t≤finish p e+11) := by
  obtain ⟨g,v⟩ := sound h
  let e := epoch p (t-3)
  have a := age p e
  refine ⟨e,?_⟩
  rcases stationary g v (show epoch p (t-3)=e from rfl) with ⟨b,r⟩|r
  · exact .inl ⟨b,by omega⟩
  right
  omega

end Rule30.TrackFlag.Walk.Feed
