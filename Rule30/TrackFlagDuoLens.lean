import Rule30.TrackFlagDuoMotion

/-! Two-bit observations. A definite stop can be inferred when no
extension of the old pair fits unit motion. A different and weaker
condition suffices for reporting. The three pairs 00, 01, 11 cannot
follow one another during two successive unit moves. -/
namespace Rule30.TrackFlag.Walk.Duo
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 1800000

abbrev Sight := Bool × Bool
def blank : Sight := (false,false)
def tip : Sight := (false,true)
def peak : Sight := (true,true)

def stopped (a b : Sight) :=
  if a.2 then a.1 == b.1 else (a.1 != b.1) && !b.2

def view (p : CTS.Program) (x : Row) (t : Nat) : Sight :=
  (run x t (path p t),run x t (path p t+1))

def tag (f : Nat → Sight) : Nat → Bool
  | 0 => false
  | t+1 => stopped (f t) (f (t+1))

def key (f : Nat → Sight) (t : Nat) := tag f (t-3)

variable {p : CTS.Program} {t e : Nat} {x : Row} {r : Int}

theorem atRay (h : path p t=r+↑t) (x : Row) :
    view p x t=(frame x t r,frame x t (r+1)) := by
  rw [view,h,frame,frame,show r+↑t+1=r+1+↑t by omega]

theorem quietAt (h : path p t=r+↑t) (x : Row) :
    view p x t=blank ↔ quiet x t r := by
  rw [atRay h,quiet,blank,Prod.mk.injEq]

theorem noTag (a b c d : Bool) :
    stopped (a,b) (localRule a b c,localRule b c d)=false := by
  decide +revert

theorem sound (h : tag (view p x) t=true) : 0<t ∧ velocity p t=0 := by
  cases t with
  | zero => contradiction
  | succ t =>
    have g : 0<t+1 := Nat.succ_pos _
    refine ⟨g,?_⟩
    rcases moves (p:=p) g with v|v
    · exact v
    let r := path p t-↑t
    rw [velocity,Nat.add_sub_cancel] at v
    rw [tag,atRay (r:=r) (by unfold r;omega),atRay (r:=r) (by unfold r;omega),
      update,update,show r+1+1=r+2 by omega,noTag] at h
    contradiction

theorem reject (a b c d y z : Bool) :
    let m := localRule a b c
    let n := localRule b c d
    let u := localRule c d y
    let v := localRule d y z
    (a,b)=blank → (m,n)=tip → (localRule m n u,localRule n u v)≠peak := by
  decide +revert

theorem barrier (g : 0<t) (a : view p x (t-1)=blank) (b : view p x t=tip)
    (c : view p x (t+1)=peak) : velocity p t=0 ∨ velocity p (t+1)=0 := by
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
    exact False.elim (reject _ _ _ _ _ _ a b c)

end Rule30.TrackFlag.Walk.Duo
