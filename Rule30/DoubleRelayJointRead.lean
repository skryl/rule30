import Rule30.DoubleRelayJointMarker

/-!
Exact observation from a finite support interval. The first two bits
of Y are read directly from two sites, a four-value interval
from the left edge. This observation also applies after switching one
site of an already running row.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine
open Ruler

def reach (x : Row) : Nat → Nat
  | 0 => 0
  | k+1 => if x (-↑(k+1:Nat)) then k+1 else reach x k

variable {x : Row} {q : Bool} {m n y r : Nat}

theorem Edge.find (h : Edge x r) (k : Nat) (ok : r≤k) : reach x k=r := by
  induction k with
  | zero => rw [show r=0 by omega];rfl
  | succ k ih =>
    rw [reach]
    by_cases e : r=k+1
    · rw [←e,if_pos h.one]
    rw [h.west _ (by omega),if_neg (by decide),ih (by omega)]

def value (q : Bool) (n : Nat) (a b : Bool) :=
  let base := amount q n
  base+(number a b+4-base%4)%4

def full (x : Row) (k : Nat) :=
  let m := reach x k / 512
  if x 0 then state (select x) (value (select x) m (low x) (high x))
  else midpoint (!x 1) (value (!x 1) m (!low x) (!high x))

theorem rebuild (h : amount q n≤y ∧ y<amount q n+4) :
    value q n (bit y) (bit (y/2))=y := by
  have g : number (bit y) (bit (y/2))=y%4 := by
    rw [← (code false y).bits.2.1,← (code false y).bits.2.2]
    exact modulo false y
  rw [value,g]
  omega

theorem fits (q : Bool) (n : Nat) (a b : Bool) :
    let y := value q n a b
    (amount q n ≤ y ∧ y<amount q n+4) ∧ bit y=a ∧ bit (y/2)=b := by
  dsimp only [value,number]
  cases a <;> cases b <;> simp [bit] <;> omega

theorem Installed.opening (h : Installed x q n y) (k : Nat) (ok : 512*n+3≤k) :
    full x k=state q y := by
  rw [full,h.edge.find k ok,if_pos h.body.pc.1,h.body.bits.1,
    h.body.bits.2.1,h.body.bits.2.2,show (512*n+3)/512=n by omega,rebuild h.band]

theorem Installed.midpoint (h : Installed x q n y) (k : Nat) (ok : 512*n+3+2≤k) :
    full (frame x 1) k=midpoint q y := by
  obtain ⟨_,z,p,_,a,b⟩ := h.body.pc
  rw [full,h.edge.tick.find k ok,z,if_neg (by decide),p,a,b,Bool.not_not,
    Bool.not_not,Bool.not_not,show (512*n+3+2)/512=n by omega,rebuild h.band]

theorem Installed.observe (h : Installed x q n y) (k t : Nat)
    (ok : 512*n+3+2*whenAt t≤k) :
    full (frame x (whenAt t)) k=source q y t := by
  induction t using Nat.strongRecOn generalizing x q n y with
  | ind t ih =>
    match t with
    | 0 =>
      rw [show whenAt 0=0 by rfl,Ruler.origin]
      exact h.opening k (by omega)
    | 1 =>
      rw [source,iterateSource,test]
      exact h.midpoint k ok
    | t+2 =>
      have e : whenAt (t+2)=256+whenAt t := by unfold whenAt;omega
      rw [e] at ok ⊢
      rw [Ruler.add,jump]
      exact ih t (by omega) h.step (by omega)

theorem Installed.switch (h : Installed x q (2*m) y) (t k : Nat)
    (ok : 1024*m+3+2*whenAt t≤k) :
    full (frame x (whenAt t)) k=source q y t ∧
    full (frame (Recurrent.toggle x 3) (whenAt t)) k=source (!q) y t :=
  ⟨h.observe k t (by omega),h.reverse.observe k t (by omega)⟩

/-- The source and the one-site counterfactual agree on Y at the
intervention, then take opposite exits. Both run indefinitely. -/
theorem reroute (q : Bool) (y i t k : Nat)
    (ok : 4096*(y/4)+1024*i+3+2*whenAt t≤k) :
    let x := frame (line q y) (512*i)
    full (frame x (whenAt t)) k=source q (y+i) t ∧
    full (frame (Recurrent.toggle x 3) (whenAt t)) k=source (!q) (y+i) t :=
  ((prepared q y).cycle i).switch t k (by omega)

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine
