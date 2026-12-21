import Rule30.ComplexitySharedIndex

/-! Select a single initial site without evaluating the route. -/
namespace Rule30.Complexity.Uniform.Route.Shared
open Actions (Cell)
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
set_option maxHeartbeats 5500000
set_option Elab.async false

variable {α : Type} {n : Nat}
variable (a : Edges α n) (f : Bool)

def read : Nat → Nat → Fin n → Option (Fin n) → Drive → Wire α
  | 0,t,x,some z,m => put m (a t x z)
  | 0,t,x,none,m => repeatAt n 10 (fun y => put m (a t x y))
  | d+1,t,x,z,m =>
    let w := count n f d z.isSome
    let k := count n f d true
    let e := code m
    splitAt (head n f d)
      (if f then put e.a .o else read d t x none e.a)
      (repeatAt n (group n f d z.isSome) fun y =>
        splitAt (w+k)
          (splitAt w (read d (t+2^d) y z e.b) (read d t x (some y) e.c))
          (read d (t+2^d) y z e.d))

theorem indexed (d t : Nat) (x : Fin n) (z : Option (Fin n)) (m : Drive) :
    Reads (program a f d t x z m) (read a f d t x z m) := by
  induction d generalizing t x z m with
  | zero =>
    cases z with
    | some z => rw [program,read];exact short _ _
    | none => rw [program,read];exact blocks (by decide) (fun _ => ten _ _) (fun _ => short _ _)
  | succ d ih =>
    rw [program,read]
    apply combine
    · unfold head
      split
      · exact ten _ _
      · exact length _ _ _ _ _ _ _
    · split
      · exact short _ _
      · exact ih _ _ _ _
    apply blocks
    · have l := positive n (Nat.zero_lt_of_lt x.isLt) f d true
      unfold group
      omega
    · intro y
      simp only [three,List.length_append,length,group]
      rfl
    intro y
    unfold three
    apply combine
    · rw [List.length_append,length,length];rfl
    · exact combine (length _ _ _ _ _ _ _) (ih _ _ _ _) (ih _ _ _ _)
    exact ih _ _ _ _

def query (d t : Nat) (x z : Fin n) :=
  splitAt (count n f d true) (read a f d t x (some z) 0) (fun _ => .z)

theorem select (d t : Nat) (x z : Fin n) (i : Nat) (h : i<(script a f d t x z).length) :
    query a f d t x z i=(script a f d t x z)[i] := by
  have b : Reads (script a f d t x z) (query a f d t x z) :=
    combine (length _ _ _ _ _ _ _) (indexed _ _ _ _ _ _ _) lastZero
  exact Option.some.inj ((b i h).symm.trans (List.getElem?_eq_getElem h))

def raw (d t : Nat) (x z : Fin n) := grid (count n f d true+1) (query a f d t x z)

theorem direct (v : α → Bool) (g : Next n) (h : Graph v a g) (b : Valid f g)
    (d t : Nat) (x z : Fin n) :
    Balanced.predict (time n f d) (fun j=>load v (raw a f d t x z j.val)) =
      decide (go g d t x=some z) := by
  have e := regular v (script a f d t x z) (query a f d t x z) (select a f d t x z)
  rw [size,finish a f v g h b] at e
  exact e

end Rule30.Complexity.Uniform.Route.Shared
