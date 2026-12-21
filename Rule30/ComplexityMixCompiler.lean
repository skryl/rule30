import Rule30.ComplexityMixTree
import Rule30.ComplexityAlarmGraph

/-!
Compile reachability on every n-vertex directed graph. For each
input size, start and target, a single fixed list of pins works for
ALL assignments of the adjacency bits. The proof is nonuniform.
Finding masks by exhaustive search may take exponential time.
-/
namespace Rule30.Complexity.Uniform.Mix
set_option maxHeartbeats 4000000
set_option maxRecDepth 7800
set_option Elab.async false
variable {α β γ : Type} {n b : Nat}

open Parity (Link Program)
open Positive
open Reach (Path)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Rotor.Cap (detector)
variable {d k e : Nat}

def pins (m : Trial n b) : Link (n*b) → Pin (Arc n) :=
  fun (t,i,j) => if m t (lane j) i then
    if home i=home j then .o else .x (home i,home j)
  else .z

theorem loaded (g : Graph n) (m : Trial n b) :
    load g ∘ pins m=matrix g m := by
  funext ⟨t,i,j⟩
  by_cases u : home i=home j <;>
    cases f : m t (lane j) i <;> simp [pins,matrix,load,allowed,u,f]

def member (m : Trial n b) (s : Node n b) (z : Fin n) (d : Nat) (j : Fin b) :=
  Parity.product (pins m) d 0 s (pack z j)

theorem output (g : Graph n) (m : Trial n b) (s : Node n b) (z : Fin n) (d : Nat) (j : Fin b) :
    (member m s z d j).value g=wave g m s (2^d) (pack z j) := by
  rw [member,Parity.result,loaded,paths]

def single (m : Trial n b) (r : Fin b) (x z : Fin n) (d e : Nat) :=
  reduce r (member m (pack x r) z d) e

theorem value (g : Graph n) (m : Trial n b) (r : Fin b) (x z : Fin n) (d : Nat)
    (h : b≤2^e) : (single m r x z d e).value g=true ↔ test (pack x r) z (2^d) m g=true := by
  rw [single,reduce_value _ _ _ h,test,lit,exists_iff]
  simp only [output]

def compile (f : Fin (n*n+1) → Trial n (d+1)) (x z : Fin n) (e k : Nat) :=
  reduce 0 (fun i=>single (f i) 0 x z d e) k

def work (n d e k : Nat) := (10*(6*(n*(d+1)))^d+14)*6^(e+k)

theorem cost (f : Fin (n*n+1) → Trial n (d+1)) (x z : Fin n) (e k : Nat) :
    (compile f x z e k).length+14=work n d e k := by
  rw [compile,work,Nat.pow_add,←Nat.mul_assoc]
  apply reduce_size
  intro i
  apply reduce_size
  intro j
  rw [member,Parity.length]

theorem correct (x z : Fin n) (h : n≤2^d) (l : d+1≤2^e) (r : n*n+1≤2^k) :
    ∃p : Program (Arc n),p.length+14=work n d e k ∧
      ∀g : Graph n,p.value g=true ↔ Path g x z := by
  obtain ⟨f,u⟩ := cover (0 : Fin (d+1)) x z h (by rw [Nat.pow_succ,Nat.mul_comm];exact Nat.le_refl _)
  refine ⟨compile f x z e k,cost _ _ _ _ _,?_⟩
  intro g
  rw [compile,reduce_value _ _ _ r,←u]
  simp only [value _ _ _ _ _ _ l]

theorem enough_calls (h : n≤2^d) : n*n+1≤2^(d+d+1) := by
  have p := Nat.mul_le_mul h h
  have q : 0<(2:Nat)^d*2^d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  rw [Nat.pow_succ,Nat.pow_add]
  omega

/-- Ordinary timed prediction and a separate occurrence reduction,
both built from the same masked path program. -/
theorem physical (x z : Fin n) (h : n≤2^d) :
    ∃p : Program (Arc n),p.length+14=work n d d (d+d+1) ∧
      p.time+6780*14=6792+6780*work n d d (d+d+1) ∧
      ∀g : Graph n,
        (Balanced.predict p.time (fun j=>load g (p.wire j.val))=true ↔ Path g x z) ∧
        (detector.eventually (Alarm.row (p.pins 0) g) ↔ Path g x z) := by
  obtain ⟨p,l,u⟩ := correct x z h (show d+1≤2^d from Nat.lt_two_pow_self) (enough_calls h)
  refine ⟨p,l,?_,?_⟩
  · rw [Program.time,clock];omega
  intro g
  rw [Program.physical,Program.alarms,u]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Rule30.Complexity.Uniform.Mix
