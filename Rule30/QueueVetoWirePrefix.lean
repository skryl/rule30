import Rule30.QueueVetoWirePanel

/-! After a known prefix, any remaining differences have to
reach the corresponding lower taps. Arbitrary nontap variation
cannot stand in for them. -/
namespace Rule30.QueueVeto.Wire
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock)
open Pulse (Word)

variable {c : Clock} {x y : Row} {k m : Nat} {p u v : Word} {b : Bool}

open Queue.Binary in
theorem binaryPrefix (k : Nat) (p u : Word) :
    age k (p++u)%2^(k+p.length+1)=age k p%2^(k+p.length+1) := by
  have a : age k (p++u)=age k p+2^(k+p.length+1)*body u := by
    rw [age,age,appended,Nat.pow_succ',Nat.pow_add,Nat.mul_comm 2 (2^k*_),
      Nat.mul_assoc (2^k) _ 2,Nat.mul_assoc (2^k) _ (body u),←Nat.mul_add]
    congr 1
    rw [Nat.mul_add,Nat.add_right_comm,Nat.mul_assoc,Nat.mul_left_comm 2 (2^p.length)]
  rw [a,Nat.add_mul_mod_self_left]

open Queue in
theorem queuePrefix (k : Nat) (p u : Word) :
    launch k (p++u)%2^(k+3*p.length+1)=launch k p%2^(k+3*p.length+1) := by
  rw [added,←twice u,←Nat.mul_assoc,←Nat.pow_succ,limit,Nat.add_comm,Nat.add_mul_mod_self_left]

open Queue.Binary in
theorem binaryTail (h : parse c m x k (p++u)=true) (g : parse c m y k (p++v)=true)
    (lu : (p++u).length≤capacity c m k) (lv : (p++v).length≤capacity c m k)
    (t : ∀ i,k+p.length+1≤i → i<bits c m k (p++v) → x (c.tap i)=y (c.tap i)) :
    u=v := by
  have a : bits c m k (p++u)=bits c m k (p++v) := by unfold bits;omega
  rw [parse,a] at h
  have z := digits h g (by rw [binaryPrefix,binaryPrefix])
    (by simp only [bits,List.length_append];omega) t
  exact List.append_cancel_left ((compare lu).mp z).2.symm

open Queue.Fast in
theorem queueTail (h : c.parse x k (p++u)=true) (g : c.parse y k (p++v)=true)
    (t : ∀ i,k+3*p.length+1≤i → i<min (precision k (p++u)) (precision k (p++v)) →
      x (c.tap i)=y (c.tap i)) :
    u=v := by
  rw [Clock.parse] at h g
  apply List.append_cancel_left (as:=p)
  rcases Nat.le_total (precision k (p++v)) (precision k (p++u)) with l|l
  · rw [Nat.min_eq_right l] at t
    have z := digits (reduce h l) g (by rw [queuePrefix,queuePrefix])
      (by simp only [precision,List.length_append];omega) t
    exact (comparison ..).mp z
  rw [Nat.min_eq_left l] at t
  have z := digits h (reduce g l) (by rw [queuePrefix,queuePrefix])
    (by simp only [precision,List.length_append];omega) t
  exact ((comparison ..).mp z.symm).symm

variable (hx : Coupler.Panel x (c.tap (k+1)-31))
  (hy : Coupler.Panel y (c.tap (k+1)-31))

include hx hy in
open Queue.Binary in
theorem singleBinary (h : parse c m x k (b::u)=true) (g : parse c m y k (b::v)=true)
    (lu : (b::u).length≤capacity c m k) (lv : (b::v).length≤capacity c m k) :
    u=v := by
  have a := binary (p:=[]) (b:=b) (w:=u) h
  have d := binary (p:=[]) (b:=b) (w:=v) g
  exact (List.cons.inj (binaryPanel hx hy h g lu lv (a.trans d.symm))).2

include hx hy in
theorem singleQueue (h : c.parse x k (b::u)=true) (g : c.parse y k (b::v)=true) :
    u=v := by
  have a := queue (p:=[]) (b:=b) (w:=u) h
  have d := queue (p:=[]) (b:=b) (w:=v) g
  exact (List.cons.inj (queuePanel hx hy h g (a.trans d.symm))).2

end Rule30.QueueVeto.Wire
