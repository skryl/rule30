import Rule30.DoubleRelayJointVisit

/-!
The gate is a signed conditional unit operation on two physical bits.
The odd alignment subtracts and the even alignment adds. A twenty-bit
controller physically reloads both signed writes, and the controlling
bit changes at each visit.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint
open Ruler Packet

def number (a b : Bool) := a.toNat+2*b.toNat
def opening (x : Row) (d : Bool) := number (A x) (B (input x d))
def closing (x : Row) (d : Bool) := number (A (output x d)) (target (input x d))

theorem arithmetic {x : Row} {d q : Bool} (h : Gate x d q) :
    closing x d=(opening x d+(if d then 3 else 1)*q.toNat)%4 := by
  obtain ⟨g,e,v,_⟩ := gate h
  rw [closing,opening,toffoli g,e,v,h.act.1]
  exact (show ∀ a b d q : Bool,
    number (a ^^ q) (b ^^ ((if d then a ^^ q else a) && q))=
    (number a b+(if d then 3 else 1)*q.toNat)%4 by decide) _ _ _ _

namespace Machine

def profile (q : Bool) := 0xebc93+8*q.toNat
def word (q a b : Bool) := b.toNat+2*a.toNat+4*profile q
def Code (x : Row) (q a b : Bool) :=
  ∀ j≥ -2, x j=(word q a b).testBit (j+2).toNat
def view (x : Row) : Row := fun j => x (j-1)
def low (x : Row) := x (-1)
def high (x : Row) := x (-2)
def select (x : Row) := x 3
def raw (x : Row) := number (low x) (high x)
def next (x : Row) := frame x 256

private theorem small (q a b : Bool) : word q a b<2^22 := by decide +revert +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem table (q a b : Bool) :
    evolve (word q a b) 256=word (!q) (a ^^ q) (b ^^ (a && q)) := by
  cases q <;> cases a <;> cases b <;> decide +kernel

variable {x : Row} {q a b : Bool}

theorem Code.bits (h : Code x q a b) : select x=q ∧ low x=a ∧ high x=b := by
  rw [select,low,high,h _ (by decide),h _ (by decide),h _ (by decide)]
  cases q <;> cases a <;> cases b <;> decide

theorem Code.live (h : Code x q a b) : Gate (view x) true q := by
  intro i hi
  change i<5 at hi
  rw [view,h _ (by omega),show ((1:Int)+↑i-1+2).toNat=i+2 by omega]
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    cases q <;> cases a <;> cases b <;> rfl

theorem Code.step (h : Code x q a b) :
    Code (next x) (!q) (a ^^ q) (b ^^ (a && q)) := by
  intro j hj
  have v : Has x (-2) ((j+2).toNat+1+2*256) (word q a b) := by
    intro i _
    rw [h _ (by omega),show ((-2:Int)+↑i+2).toNat=i by omega]
  have f := v.after (m:=(j+2).toNat+1) 256 (by omega) (j+2).toNat (by omega)
  rw [table,show (-2:Int)+↑(256:Nat)+↑(j+2).toNat=j+↑(256:Nat) by omega] at f
  exact f.symm

theorem Code.loaded (h : Code x q a b) :
    A (view (next x))=A (output (view x) true) ∧
    B (input (view (next x)) true)=target (input (view x) true) := by
  have z : A (view x)=a := h.bits.2.1
  have w : B (view x)=b := h.bits.2.2
  have p : A (view (next x))=(a ^^ q) := h.step.bits.2.1
  have s : B (view (next x))=(b ^^ (a && q)) := h.step.bits.2.2
  obtain ⟨g,e,t,r⟩ := gate h.live
  rw [(gate h.step.live).2.2.2,toffoli g,e,t,r,h.live.act.1,z,w,p,s]
  cases a <;> cases b <;> cases q <;> decide

theorem Code.cycle (h : Code x q a b) :
    select (next x)=(!select x) ∧ raw (next x)=(raw x+(select x).toNat)%4 ∧
    closing (view x) true=(opening (view x) true+3*(select x).toNat)%4 ∧
    opening (view (next x)) true=closing (view x) true := by
  obtain ⟨r,u,v⟩ := h.bits
  obtain ⟨s,l,g⟩ := h.step.bits
  rw [raw,raw,r,u,v,s,l,g,arithmetic h.live]
  have restored : opening (view (next x)) true=closing (view x) true := by
    rw [opening,closing,h.loaded.1,h.loaded.2]
  rw [restored,arithmetic h.live]
  refine ⟨rfl,?_,rfl,rfl⟩
  cases a <;> cases b <;> cases q <;> decide

theorem Code.reversed (h : Code x q a b) : Code (Recurrent.toggle x 3) (!q) a b := by
  intro j hj
  rw [Recurrent.toggle,h j hj]
  have v (q : Bool) : word (!q) a b=word q a b ^^^ (1 <<< 5) := by
    cases q <;> cases a <;> cases b <;> rfl
  rw [v q,Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow]
  by_cases e : j=3
  · subst j;simp
  simp [e,show 5≠(j+2).toNat by omega]

end Machine
end Rule30.Two.SignedRelay.Restore.Orbit.Joint
