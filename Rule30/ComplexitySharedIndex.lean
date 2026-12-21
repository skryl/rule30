import Rule30.ComplexitySharedSize
import Rule30.ComplexityRouteIndex

/-! Address arithmetic for the unequal subprograms. Every recursive
selection descends into just one child and reads no input values. -/
namespace Rule30.Complexity.Uniform.Route.Shared
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 3200000
set_option Elab.async false

variable {α : Type} {n d : Nat}
abbrev Wire (α : Type) := Nat → Pin α
def Reads (p : Plan α) (f : Wire α) := ∀i,i<p.length → p[i]?=some (f i)

def splitAt (s : Nat) (f g : Wire α) : Wire α := fun i =>
  if i<s then f i else g (i-s)

def repeatAt (n k : Nat) (f : Fin n → Wire α) : Wire α := fun i =>
  if l : i/k<n then f ⟨_,l⟩ (i%k) else .z

theorem combine {a b : Plan α} {f g : Wire α}
    (e : a.length=d) (p : Reads a f) (q : Reads b g) :
    Reads (a++b) (splitAt d f g) := by
  intro i l
  rw [List.length_append] at l
  rw [splitAt]
  split
  · rw [List.getElem?_append_left (by omega),p _ (by omega)]
  · rw [List.getElem?_append_right (by omega),e,q _ (by omega)]

theorem blocks {a : Fin n → Plan α} {f : Fin n → Wire α} (v : 0<d)
    (e : ∀j,(a j).length=d) (p : ∀j,Reads (a j) (f j)) :
    Reads ((List.finRange n).flatMap a) (repeatAt n d f) := by
  intro i l
  rw [width a e,List.length_finRange] at l
  have h : i/d<n := (Nat.div_lt_iff_lt_mul v).mpr l
  have k := Nat.mod_lt i v
  have u := lookup a e _ _ h k
  rw [Nat.mul_comm _ d,Nat.div_add_mod] at u
  rw [repeatAt,dif_pos h,u,p _ _ (by rw [e];exact k)]

theorem short (m : Drive) (b : Pin α) : Reads (word m b) (put m b) := by
  intro i h
  rw [ten] at h
  simp only [word,List.getElem?_map,List.getElem?_range h,Option.map_some]
  rfl

theorem lastZero : Reads ([.z] : Plan α) (fun _ => .z) := by
  intro i h
  have l : i<1 := h
  rw [show i=0 by omega]
  rfl

end Rule30.Complexity.Uniform.Route.Shared
