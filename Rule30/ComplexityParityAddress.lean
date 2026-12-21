import Rule30.ComplexityParityIndex

/-! A single cell address only needs one midpoint at every scale.
Each of the six visits chooses the next mode and one of the halves.
No matrix entry is inspected to compute this address. -/
namespace Rule30.Complexity.Uniform.Parity
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 6000000
set_option maxRecDepth 9500
set_option Elab.async false
variable {α : Type} {n d : Nat}

variable (a : Link n → Pin α)

def stride (n d : Nat) := 10*(6*n)^d

def read : Nat → Nat → Fin n → Fin n → Swap → Nat → Pin α
  | 0,t,x,z,m,i => put m (a (t,x,z)) i
  | d+1,t,x,z,m,i =>
    let w := stride n d
    let j := i/(6*w)
    let u := (i%(6*w))/w
    let r := (i%(6*w))%w
    let e := code m
    if l : j<n then
      let y : Fin n := ⟨j,l⟩
      match u with
      | 0 => read d t x y e.a r
      | 1 => read d (t+2^d) y z e.b r
      | 2 => read d t x y e.c r
      | 3 => read d (t+2^d) y z e.d r
      | 4 => read d t x y e.e r
      | _ => read d (t+2^d) y z e.f r
    else .z

theorem stride_step (n d : Nat) : stride n (d+1)=n*(6*stride n d) := by
  unfold stride
  rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ (6*n),Nat.mul_comm 6 n,Nat.mul_assoc]

theorem indexed (d t : Nat) (x z : Fin n) (m : Swap) (i : Nat) (h : i<stride n d) :
    ((product a d t x z).pins m)[i]?=some (read a d t x z m i) := by
  induction d generalizing t x z i m with
  | zero =>
    have h : i<10 := by simpa [stride] using h
    simp only [read,product,Program.leaf,List.getElem?_map,List.getElem?_range h,Option.map_some]
    rfl
  | succ d ih =>
    let w := stride n d
    have pos : 0<w := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.zero_lt_of_lt x.isLt)))
    have s : 0<6*w := by omega
    rw [stride_step] at h
    have l := (Nat.div_lt_iff_lt_mul s).mpr h
    have r := Nat.mod_lt i s
    rw [product,show i=i/(6*w)*(6*w)+i%(6*w) by rw [Nat.mul_comm,Nat.div_add_mod]]
    rw [Program.lookup _ (d:=6*w) (by
      intro j; simp only [Program.times,length];unfold w stride;omega) _ _ _ l r]
    rw [Nat.mul_comm _ (6*w),Nat.div_add_mod,read]
    dsimp only
    rw [dif_pos l]
    have k : (i%(6*w))/w<6 := (Nat.div_lt_iff_lt_mul pos).mpr r
    have j := Nat.mod_lt (i%(6*w)) pos
    have u := Program.six (d:=w) (product a d t x ⟨_,l⟩) (product a d (t+2^d) ⟨_,l⟩ z)
      (length _ _ _ _ _) (length _ _ _ _ _) m _ _ k j
    rw [Nat.mul_comm (i%(6*w)/w) w,Nat.div_add_mod] at u
    rw [u]
    unfold w at *
    generalize i%(6*stride n d)/stride n d=b at k ⊢
    rcases b with (_|_|_|_|_|_|b)
    all_goals try omega
    all_goals exact ih _ _ _ _ _ j

def query (d t : Nat) (x z : Fin n) (i : Nat) :=
  if i<stride n d then read a d t x z 0 i else .z

theorem select (d t : Nat) (x z : Fin n) (i : Nat) :
    (product a d t x z).select i=query a d t x z i := by
  let p := product a d t x z
  have s : (p.pins 0).length=stride n d := (p.size 0).trans (length _ _ _ _ _)
  have e : p.select i=(p.commands[i]?).getD .z := by
    rw [Program.select]
    split
    next h => rw [List.getElem?_eq_getElem h];rfl
    next h => rw [List.getElem?_eq_none (by omega)];rfl
  rw [e,Program.commands,query]
  split
  next h =>
    rw [List.getElem?_append_left (by omega),indexed _ _ _ _ _ _ _ h];rfl
  next h =>
    rw [List.getElem?_append_right (by omega)]
    cases i-(p.pins 0).length <;> rfl

def raw (d t : Nat) (x z : Fin n) :=
  grid (stride n d+1) (query a d t x z)

theorem direct (v : α → Bool) (d t : Nat) (x z : Fin n) :
    Balanced.predict (6792+67800*(6*n)^d) (fun j=>load v (raw a d t x z j.val)) =
      low (ways (load v ∘ a) d t x z) := by
  have h := physical v a d t x z
  dsimp only at h
  have k : (product a d t x z).select=query a d t x z :=
    funext (select a d t x z)
  rw [cost,Program.wire,k,length] at h
  exact h

end Rule30.Complexity.Uniform.Parity
