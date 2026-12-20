import Rule30.GridRevisitOdometerUse

/-!
The post-release physical write commands distinguish all words, not
only adjacent powers of two. Every pair has a fixed separating receiver.
The time bound depends on that receiver and the program, not on the
values stored, or how long it has been since the pulse arrived.
-/
namespace Rule30.Grid.Revisit.Meter.Board
open Quart (Job State)
open Quart.Finite (legal)
open Ruler (frame)

variable {qs : List Job} {s : State} {x y z r : Row} {j : Int}

theorem triple (h : Rightmost x y j) (p : Rightmost y z j) (q : Rightmost z r j) :
    Rightmost x r j :=
  ⟨(by decide : ∀a b c d : Bool,a≠b → b≠c → c≠d → a≠d) _ _ _ _ h.1 p.1 q.1,
   fun i hi => (h.2 i hi).trans ((p.2 i hi).trans (q.2 i hi))⟩

theorem oddPath (h : legal s qs) (w : Bits) (k : Nat) :
    ∀r a, 2^k≤a →
      Rightmost (reading (a+2^k*(2*r+1)) qs w s) (reading a qs w s) (tap k) := by
  have p (a : Nat) (l : 2^k≤a) :
      Rightmost (reading (a+2^k) qs w s) (reading a qs w s) (tap k) := by
    have z := bound k
    have u := retained h a w k 0 (by unfold floor;unfold leading at z;omega)
    rw [Ruler.origin,Ruler.origin] at u
    exact u
  intro r
  induction r with
  | zero => simpa using p
  | succ r ih =>
    intro a l
    let b := a+2^k*(2*r+1)
    have u := p b (by unfold b;omega)
    have v := p (b+2^k) (by omega)
    rw [show a+2^k*(2*(r+1)+1)=b+2^k+2^k by
      unfold b
      rw [show 2*(r+1)+1=(2*r+1)+1+1 by omega,Nat.mul_succ,Nat.mul_succ]
      omega]
    exact triple v u (ih a l)

theorem separate (h : legal s qs) (w : Bits) (m : Nat) (a b : Nat) (l : a<b) (u : b<2^m) :
    ∃k,k<m ∧
      Rightmost (reading (2^m+b) qs w s) (reading (2^m+a) qs w s) (tap k) := by
  obtain ⟨k,r,p⟩ := Ruler.decompose (b-a) (by omega)
  have e : 2^k<2^m := by rw [Nat.mul_succ] at p;omega
  have g : k<m := by
    apply Nat.lt_of_not_le
    intro z
    exact Nat.not_le_of_lt e (Nat.pow_le_pow_right (by decide) z)
  refine ⟨k,g,?_⟩
  rw [show 2^m+b=2^m+a+2^k*(2*r+1) by omega]
  exact oddPath h w k r _ (by omega)

theorem commands (h : legal s qs) (w : Bits) (m : Nat) (a b : Nat) (l : a<b) (u : b<2^m) :
    let x := reading (2^m+a) qs w s
    let y := reading (2^m+b) qs w s
    ∃k,k<m ∧ ∀t, frame x t (tap k)≠frame y t (tap k) ∧
      ∃v, t≤v ∧ v≤t+(marker qs w-(tap k+1)).toNat ∧
        writes x v (tap k-1)≠writes y v (tap k-1) := by
  obtain ⟨k,g,p⟩ := separate h w m a b l u
  refine ⟨k,g,fun t => ⟨Ne.symm (Ruler.front p t).1,?_⟩⟩
  obtain ⟨v,r,b,q⟩ := usage p (eastHigh _ _ _ _) (by have := western k;unfold marker place;omega) t
  exact ⟨v,r,b,Ne.symm q⟩

end Rule30.Grid.Revisit.Meter.Board
