import Rule30.CouplerStripeQuartetSignalMirror
import Rule30.CouplerStripeQuartetCarryResult

/-! The finite stream comes from the six literal moving cells
at offsets three through eight. All steps use ordinary Rule 30. -/
namespace Rule30.WriteChain.Quartet.Signal
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def raw (s : Cell) (w : Bool) : Block :=
  ⟨s.val+32*w.toNat,by cases w <;> simp <;> omega⟩

theorem append (s : Cell) (q w : Bool) :
    raw (move s q) (emit s w)=shift (raw s w) q := by decide +revert +kernel

theorem visible (s : Cell) (w : Bool) : output (raw s w)=w := by decide +revert +kernel

def sample (x : Row) (k : Int) (u i : Nat) :=
  raw (cells x k (u+i+1)) (target x k (u+i+1))

def input (x : Row) (k : Int) (u i : Nat) := ray x (u+i) k

variable {x : Row} {k : Int} {s u P : Nat}

theorem repeats (h : Engine x s k P) (b : s+setupTime P≤u)
    (j : Nat) (l : j≤9) :
    ray x (u+2*P) (k+↑j)=ray x u (k+↑j) := by
  have e (i : Nat) : ray x (s+i) k=ray x (s+2*P+i) k := by
    rw [show s+2*P+i=s+i+P+P by omega,h.source.flips _ (by omega),
      h.source.flips _ (by omega),Bool.not_not]
  have q := h.source.sync (h.source.later (t:=s+2*P) (by omega)) h.residue e j l
    (u-s) (by unfold setupTime at b;omega)
  rw [show s+2*P+(u-s)=u+2*P by omega,show s+(u-s)=u by omega] at q
  exact q.symm

theorem driven (h : Engine x s k P) (b : s+setupTime P≤u) :
    Driven (sample x k u) (input x k u) P := by
  constructor
  · intro i
    unfold sample input
    rw [←Nat.add_assoc u i,produced,h.source.moves (by omega),append]
  · intro i
    unfold input
    rw [←Nat.add_assoc,h.source.flips _ (by omega)]
  intro i
  have r (j : Int) (l : 0≤j ∧ j≤9) :
      ray x (u+i+1+2*P) (k+j)=ray x (u+i+1) (k+j) := by
    have w := repeats h (u:=u+i+1) (by omega) j.toNat (by omega)
    rwa [show (↑j.toNat:Int)=j by omega] at w
  unfold sample cells target
  rw [show u+(i+P+P)+1=u+i+1+2*P by omega,r 3 (by decide),r 4 (by decide),
    r 5 (by decide),r 6 (by decide),r 7 (by decide),r 8 (by decide)]

end Rule30.WriteChain.Quartet.Signal
