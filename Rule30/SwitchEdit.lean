import Rule30.SwitchSupport

/-!
Replace the three live cells at the read interface by arbitrary
independent bits. The lower result selects, or is selected by, the
same local rule as in the ordinary orbit. Every following record
still runs on its scheduled rays.
-/
namespace Rule30.Switch
open Diagonal.Packets
open Ground (right)
open Packet

def replace (r : Row) (i : Int) (a b z : Bool) :=
  Forward.put (Forward.put (Forward.put r (i-18) a) (i-17) b) (i-16) z

theorem untouched (r : Row) (i : Int) (a b z : Bool) (j : Int)
    (h : j≠i-18) (k : j≠i-17) (l : j≠i-16) :
    replace r i a b z j=r j := by
  simp [replace,Forward.put,h,k,l]

variable {r q : Row} {i : Int} {a b z e : Bool}

theorem Mid.changed (h : Mid r i a b z e q) (u v w : Bool) :
    Mid (replace r i u v w) i u v w e q := by
  refine ⟨?_,?_⟩
  · intro l hl
    obtain ⟨f,g,k⟩ := triple_bits u v w
    rcases (by omega : l=0 ∨ l=1 ∨ l=2) with l0|l1|l2
    · subst l
      rw [f,replace,Forward.put,if_neg (by omega),Forward.put,if_neg (by omega),
        Forward.put,if_pos (by omega)]
    · subst l
      rw [g,replace,Forward.put,if_neg (by omega),Forward.put,if_pos (by omega)]
    · subst l
      rw [k,replace,Forward.put,if_pos (by omega)]
  · intro j hj
    rw [untouched _ _ _ _ _ _ (by omega) (by omega) (by omega)]
    exact h.tape j hj

theorem Mid.same (h : Mid r i a b z e q) : replace r i a b z=r := by
  funext j
  by_cases f : j=i-18
  · rw [f,(h.changed a b z).bits.1,h.bits.1]
  by_cases g : j=i-17
  · rw [g,(h.changed a b z).bits.2.1,h.bits.2.1]
  by_cases k : j=i-16
  · rw [k,(h.changed a b z).bits.2.2,h.bits.2.2]
  exact untouched _ _ _ _ _ _ f g k

def middle (p : Program) (x : Bool) (k : Nat) := right (row p x) (16*k+11)

theorem present (p : Program) (x : Bool) (k : Nat) :
    let y := eval p x k
    Mid (middle p x k) (ray k) (bank (p k) y) (select (p k) y)
      (side (p k) y) (p k).e (material p (k+1)) := by
  have h := orbit p x k
  rw [unfold_material] at h
  rw [middle,Ground.add]
  exact h.start

def altered (p : Program) (x : Bool) (k : Nat) (a b z : Bool) :=
  replace (middle p x k) (ray k) a b z

theorem ordinary (p : Program) (x : Bool) (k : Nat) :
    let y := eval p x k
    altered p x k (bank (p k) y) (select (p k) y) (side (p k) y)=middle p x k :=
  (present p x k).same

theorem live (p : Program) (x : Bool) (k : Nat) (a b z : Bool) :
    Mid (altered p x k a b z) (ray k) a b z (p k).e (material p (k+1)) :=
  (present p x k).changed _ _ _

theorem resume (p : Program) (x : Bool) (k : Nat) (a b z : Bool) (n : Nat) :
    Effect (right (altered p x k a b z) (5+16*n)) (ray (k+1+n))
      (p (k+1+n)) (later p (k+1) ((p k).e ^^ mux a b z) n) := by
  have h := (live p x k a b z).finish.runs n
  rw [← Ground.add,show ray k-24-24*(n:Int)=ray (k+1+n) by unfold ray;omega] at h
  exact h

/-- Two independent data cells and an independently selectable address
are realised in the ordinary run by the same four-argument interface. -/
def load (x a b z e : Bool) : Card := ⟨z,z,b ^^ x,a ^^ (!x),e⟩

theorem complete (x a b z e : Bool) :
    let p := load x a b z e
    bank p x=a ∧ select p x=b ∧ side p x=z ∧ act p x=(e ^^ mux a b z) := by
  decide +revert +kernel

end Rule30.Switch
