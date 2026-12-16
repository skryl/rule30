import Rule30.TrackHeartbeatFinite

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! A stationary observation on the installation of age B is
one fixed column of an earlier installation of age A. Its site
is shifted east by B − A. -/

theorem translate (x : Row) (A t : Nat) (i : Int) :
    run (frame x A) t i=run x (A+t) (i+↑A) := by
  have h := congrFun (Ruler.add x A t) (i-↑t)
  simp only [frame] at h
  rw [show i-↑t+↑(A+t)=i+↑A by omega,show i-↑t+↑t=i by omega] at h
  exact h.symm

def site (i : Int) (A B : Nat) := i+↑B-↑A

theorem transfer {x : Row} {A B p t : Nat} {i : Int}
    (u : Beat (frame x B) i p t) {T : Nat} (e : B+t≤A+T) :
    Beat (frame x A) (site i A B) p T := by
  intro n h
  have g := u (A+n-B) (by omega)
  rw [translate,translate,show B+(A+n-B+p)=A+(n+p) by omega,
    show B+(A+n-B)=A+n by omega] at g
  rw [translate,translate,show site i A B+↑A=i+↑B by unfold site;omega]
  exact g

variable (a : Nat → Nat) (i b : Int)

def low (A : Nat) := A+(b-i).toNat
def high (A : Nat) := a (low i b A)+1

def bound (A : Nat) (period warm : Nat → Nat) :=
  let l := low i b A
  let r := high a i b A
  limit (site i A (a l)) (site i A (a r)) (period l*period r)
    (max (a l+warm l) (a r+warm r)-A)

theorem Beat.times {x : Row} {j : Int} {p t : Nat} (u : Beat x j p t) (n : Nat) :
    Beat x j (p*n) t := by
  intro k h
  have g : Beat x j p k := fun r hr => u _ (by omega)
  exact g.repeat n 0

theorem Uses.more {test : Row → Bool} {a b : Int} (h : Uses test a) (m : a≤b) :
    Uses test b :=
  fun y z r => h _ _ fun t i e => r _ _ (by omega)

end Rule30.TrackHeartbeat
