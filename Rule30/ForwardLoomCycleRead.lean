import Rule30.ForwardLoomCycleFrame

/-! The data cells read directly from an ordinary row. The eastern
site numbers start at one. At the end of a populated command the
output depends on the one stored bit and on no farther cells. -/
namespace Rule30.ForwardLoom.Cycle
open Seam Watched.Control

def east (X : Row) := [X 1,X 2,X 3,X 4]
def tag (v : Nat) := [v.testBit 0,v.testBit 1,v.testBit 2,v.testBit 3]

theorem exposed {a : Set15} {x : Nat} (h : low a x) (u : Rail) (w : Word)
    (g : ∀v∈a,tag v=w) : east (build u x)=w := by
  change [x.testBit 0,x.testBit 1,x.testBit 2,x.testBit 3]=w
  rw [Watched.initial x 15 0 (by decide),Watched.initial x 15 1 (by decide),
    Watched.initial x 15 2 (by decide),Watched.initial x 15 3 (by decide)]
  exact g _ h

variable {p q : Bool} {x : Nat}

theorem homeValue (h : low (home p) x) (u : Rail) :
    east (build u x)=[false,p,false,true] :=
  exposed h u _ (by cases p <;> decide +kernel)

theorem closedValue (h : low (closed p) x) (u : Rail) :
    east (build u x)=[false,true,false,!p] :=
  exposed h u _ (by cases p <;> decide +kernel)

theorem hollowValue (h : low (hollow p) x) (u : Rail) :
    east (build u x)=[false,false,false,!p] :=
  exposed h u _ (by cases p <;> decide +kernel)

theorem returnValue (h : low (returning p) x) (u : Rail) :
    east (build u x)=[false,p,true,p] :=
  exposed h u _ (by cases p <;> decide +kernel)

theorem activeValue (h : low (latched q) x) (u : Rail) :
    east (build u x)=[false,q,false,true] :=
  exposed h u _ (by cases q <;> decide +kernel)

theorem markedValue (h : low (observed q) x) (u : Rail) :
    east (build u x)=[!q,false,true,!q] :=
  exposed h u _ (by cases q <;> decide +kernel)

theorem toggle (h : low (latched q) x) :
    low (latched (!q)) (Recall.toggle x 1) := by
  have e : ∀v∈latched q,v ^^^ 2∈latched (!q) := by cases q <;> decide +kernel
  rw [low,Recall.toggle,show 32768=2^15 by decide,Nat.xor_mod_two_pow]
  exact e _ h

end Rule30.ForwardLoom.Cycle
