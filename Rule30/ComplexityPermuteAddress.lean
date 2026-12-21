import Rule30.ComplexityPermuteSize
import Rule30.ComplexitySharedIndex
import Rule30.ComplexityAlarm

/-! Locate one ordinary input cell directly, and give two physical
readouts for the permutation product on separate initial rows. -/
namespace Rule30.Complexity.Uniform.Route.Permute
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
open Rotor.Cap (detector)
open Shared (Wire Reads splitAt repeatAt)
set_option maxHeartbeats 4800000
set_option Elab.async false
variable {α : Type} {n : Nat}

theorem short (m : Mode) (h : Hue) (p q : Pin α) :
    Reads (word m h p q) (emit .z .o p q m h) := by
  intro i hi
  rw [fifteen] at hi
  simp only [word,List.getElem?_map,List.getElem?_range hi,Option.map_some]
  rfl

variable (a : Edges α n)

def read : Nat → Nat → Fin n → Mode → Hue → End n → End n → Wire α
  | 0,t,x,m,h,p,q => emit .z .o (edge a t x p) (edge a t x q) m h
  | d+1,t,x,m,h,p,q =>
    let k := count n d
    let left := read d t x (next m) (spin m)
    splitAt (n*(k+k)+k)
      (splitAt (n*(k+k)) (repeatAt n (k+k) fun y =>
        splitAt k (left (some y) (previous y.val)) (read d (t+2^d) y m (prep m h) p q))
        (left none (previous n)))
      (emit .z .o (flag q.isSome) (flag p.isSome) m (prep m h))

theorem indexed (d t : Nat) (x : Fin n) (m : Mode) (h : Hue) (p q : End n) :
    Reads (program a d t x m h p q) (read a d t x m h p q) := by
  induction d generalizing t x m h p q with
  | zero => rw [program,read];exact short _ _ _ _
  | succ d ih =>
    rw [program,read,combine,flat]
    apply Shared.combine
    · rw [List.length_append,length,width _ (d:=count n d+count n d) (by
        intro y
        rw [block,List.length_append,length,length]),List.length_finRange]
    · apply Shared.combine
      · rw [width _ (d:=count n d+count n d) (by
          intro y
          rw [block,List.length_append,length,length]),List.length_finRange]
      · apply Shared.blocks
        · have v := positive n d
          omega
        · intro y
          rw [block,List.length_append,length,length]
        intro y
        exact Shared.combine (length ..) (ih _ _ _ _ _ _) (ih _ _ _ _ _ _)
      exact ih _ _ _ _ _ _
    exact short _ _ _ _

def pin (d t : Nat) (x z : Fin n) :=
  splitAt (count n d) (read a d t x 0 1 (some z) none) (fun _ => .z)

theorem select (d t : Nat) (x z : Fin n) (i : Nat) (e : i<(script a d t x z).length) :
    pin a d t x z i=(script a d t x z)[i] := by
  have b : Reads (script a d t x z) (pin a d t x z) :=
    Shared.combine (length ..) (indexed _ _ _ _ _ _ _ _) Shared.lastZero
  exact Option.some.inj ((b i e).symm.trans (List.getElem?_eq_getElem e))

def raw (d t : Nat) (x z : Fin n) := grid (count n d+1) (pin a d t x z)

theorem both (f : Layers n) (v : α → Bool) (g : Matrix a f v) (b : ∀t,Bij (f t))
    (d t : Nat) (x z : Fin n) :
    Balanced.predict (time n d) (fun j=>load v (raw a d t x z j.val))=decide (go f d t x=z) ∧
    (detector.eventually (Alarm.row (query a d t x z) v) ↔ go f d t x=z) := by
  have r := answer a f v g b d t x z
  have e := regular v (script a d t x z) (pin a d t x z) (select a d t x z)
  rw [size,r.1] at e
  rw [Alarm.occurs]
  exact ⟨e,r.2⟩

end Rule30.Complexity.Uniform.Route.Permute
