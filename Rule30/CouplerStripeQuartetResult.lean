import Rule30.CouplerStripeQuartetEngine

/-! The input comparison controls a recurrent instruction stream.
More controllers, with unbounded periods, arise at successively
larger positions on the same unmodified orbit. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Strip.Head.Train.Compare.Order.Bridge.Bank
  (installed tap span invert below persist get fromTime dest active deeper)

variable {x y : Row} {s n : Nat} {w : Nat → Bool} {q : Bool}

theorem scale (m : Nat) : span m=2*2^(m+1) := by
  rw [span,Nat.pow_succ]
  omega

theorem installedEngine (h : installed x s n w q) :
    Engine x s (tap n) (span n) := by
  have g : Source x s (tap n) (span n) := by
    refine ⟨?_,fun t l => (invert h t l).1,h.2.2⟩
    intro t l
    have f := below h (t-s)
    rwa [Nat.add_sub_of_le l] at f
  exact g.engine (n+1) (scale n)

theorem newEngine (h : installed x s n w q) (m : Nat) :
    Engine x (fromTime x s m+span m+1) (dest x s m) (span m) :=
  (start (fun u l => (active h m u l).zero) (fun u l => (active h m u l).flip)).engine
    (m+1) (scale m)

theorem spaced (h : installed x s n w q) (m : Nat) :
    dest x s m+10≤dest x s (m+1) := by
  have a := (newEngine h m).separate (newEngine h (m+1)) (by have a := deeper h m;omega)
  omega

theorem distinct (h : installed x s n w q) (g : installed y s n w (!q)) (u : Nat) :
    ∃j,j<7 ∧ word x (tap n) (s+u+j)≠word y (tap n) (s+u+j) := by
  apply Classical.byContradiction
  intro bad
  have e : get x s n u=get y s n u :=
    recover (k:=↑(tap n)) (s:=s+u) (t:=s+u)
      (fun i l => Classical.byContradiction fun d => bad ⟨i,l,d⟩)
  have a := persist h g u
  rw [e,Bool.xor_self] at a
  cases q <;> contradiction

theorem laterRanks (h : installed x s n w q) (j d : Nat) :
    ∃m,m>n ∧ dest x s m>j ∧ span m>d ∧
    Engine x (fromTime x s m+span m+1) (dest x s m) (span m) := by
  have a (r : Nat) : r≤dest x s r := by
    induction r with
    | zero => omega
    | succ r ih => have e := deeper h r;omega
  let m := n+j+d+1
  have e := Nat.lt_two_pow_self (n:=m)
  exact ⟨m,by unfold m;omega,Nat.lt_of_lt_of_le (by unfold m;omega) (a m),
    by unfold span;unfold m at *;omega,newEngine h m⟩

end Rule30.WriteChain.Quartet
