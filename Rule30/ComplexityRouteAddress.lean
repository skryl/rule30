import Rule30.ComplexityRouteIndex

/-! A single cell address only needs one midpoint at every scale.
Each of the four visits chooses the next mode and one of the halves.
No matrix entry is inspected to compute this address. -/
namespace Rule30.Complexity.Uniform.Route
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 6000000
set_option maxRecDepth 9500
set_option Elab.async false
variable {α : Type} {n d : Nat}

variable (a : Edges α n)

def read : Nat → Nat → Fin n → Fin n → Drive → Nat → Pin α
  | 0,t,x,z,m,i => put m (a t x z) i
  | d+1,t,x,z,m,i =>
    let w := stride n d
    let j := i/(4*w)
    let u := (i%(4*w))/w
    let r := (i%(4*w))%w
    let e := code m
    if l : j<n then
      let y : Fin n := ⟨j,l⟩
      match u with
      | 0 => read d t x y e.a r
      | 1 => read d (t+2^d) y z e.b r
      | 2 => read d t x y e.c r
      | _ => read d (t+2^d) y z e.d r
    else .z

theorem indexed (d t : Nat) (x z : Fin n) (m : Drive) (i : Nat) (h : i<stride n d) :
    (product a d t x z m)[i]?=some (read a d t x z m i) := by
  induction d generalizing t x z i m with
  | zero =>
    have h : i<10 := by simpa [stride] using h
    simp only [read,product,List.getElem?_map,List.getElem?_range h,Option.map_some]
    rfl
  | succ d ih =>
    let w := stride n d
    have pos : 0<w := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.zero_lt_of_lt x.isLt)))
    have s : 0<4*w := by omega
    rw [scale] at h
    have l := (Nat.div_lt_iff_lt_mul s).mpr h
    have r := Nat.mod_lt i s
    rw [product,show i=i/(4*w)*(4*w)+i%(4*w) by rw [Nat.mul_comm,Nat.div_add_mod]]
    rw [lookup _ (d:=4*w) (by
      intro j; simp only [meet,List.length_append,length];unfold w stride;omega) _ _ l r]
    rw [Nat.mul_comm _ (4*w),Nat.div_add_mod,read]
    dsimp only
    rw [dif_pos l]
    have k : (i%(4*w))/w<4 := (Nat.div_lt_iff_lt_mul pos).mpr r
    have j := Nat.mod_lt (i%(4*w)) pos
    have u := four (d:=w) (product a d t x ⟨_,l⟩) (product a d (t+2^d) ⟨_,l⟩ z)
      (length _ _ _ _ _) (length _ _ _ _ _) m _ _ k j
    rw [Nat.mul_comm (i%(4*w)/w) w,Nat.div_add_mod] at u
    rw [u]
    unfold w at *
    generalize i%(4*stride n d)/stride n d=b at k ⊢
    rcases b with (_|_|_|_|b)
    all_goals try omega
    all_goals exact ih _ _ _ _ _ j

def query (d t : Nat) (x z : Fin n) (i : Nat) :=
  if i<stride n d then read a d t x z 0 i else .z

theorem select (d t : Nat) (x z : Fin n) (i : Nat) (h : i<(script a d t x z).length) :
    query a d t x z i=(script a d t x z)[i] := by
  apply Option.some.inj
  rw [←List.getElem?_eq_getElem h,query,script]
  split
  next b =>
    rw [List.getElem?_append_left (by rw [length];exact b),indexed _ _ _ _ _ _ _ b]
  next b =>
    rw [size] at h
    rw [List.getElem?_append_right (by rw [length];omega),length,
      show i-stride n d=0 by omega]
    rfl

def raw (d t : Nat) (x z : Fin n) := grid (stride n d+1) (query a d t x z)

theorem direct (v : α → Bool) (f : Next n) (h : Graph v a f)
    (d t : Nat) (x z : Fin n) :
    Balanced.predict (time n d) (fun j=>load v (raw a d t x z j.val)) =
      decide (go f d t x=some z) := by
  have e := regular v (script a d t x z) (query a d t x z) (select a d t x z)
  rw [size,finish v a f h] at e
  exact e

end Rule30.Complexity.Uniform.Route
