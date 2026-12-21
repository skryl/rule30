import Rule30.ComplexityPermuteBound

/-! Selecting a command visits only one nested query. Scanning the
candidate list uses the fixed switch positions and no enable bits. -/
namespace Rule30.Complexity.Uniform.Route.Permute.Link
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Positive
open Shared (Wire Reads splitAt)
set_option maxHeartbeats 5000000
set_option Elab.async false
variable {α : Type} {n k : Nat}

def idlePin : Wire α := fun i => select .z .o .z 0 0 0 0 (i%13)

theorem filler (j : Nat) : Reads (pad (α:=α) j) idlePin := by
  induction j with
  | zero => intro i l;contradiction
  | succ j ih =>
    intro i l
    rw [pad] at l ⊢
    have e : (neutral (α:=α)).length=13 := thirteen ..
    rw [List.length_append,e] at l
    by_cases h : i<13
    · rw [List.getElem?_append_left (by omega),neutral,short _ _ _ _ _ _ (by rw [thirteen];exact h),
        idlePin,Nat.mod_eq_of_lt h]
    · rw [List.getElem?_append_right (by omega),e,ih _ (by omega)]
      unfold idlePin
      rw [Nat.mod_eq_sub_mod (show 13≤i by omega)]

abbrev LView (α : Type) (n : Nat) := End n → End n → Wire α
abbrev RView (α : Type) (n : Nat) := Fin n → Wire α

def between (k : Nat) (l : LView α n) (r : RView α n) :
    End n → List (Fin n) → Wire α
  | prev,[] => l none prev
  | prev,y::ys => splitAt (k+k) (splitAt k (l (some y) prev) (r y)) (between k l r (some y) ys)

theorem traverse {l : Left α n} {r : Right α n} {u : LView α n} {v : RView α n}
    (el : ∀p q,(l p q).length=k) (er : ∀y,(r y).length=k)
    (hl : ∀p q,Reads (l p q) (u p q)) (hr : ∀y,Reads (r y) (v y))
    (prev : End n) (ys : List (Fin n)) :
    Reads (body l r prev ys) (between k u v prev ys) := by
  induction ys generalizing prev with
  | nil => exact hl _ _
  | cons y ys ih =>
    rw [body,between]
    exact Shared.combine (by rw [List.length_append,el,er])
      (Shared.combine (el _ _) (hl _ _) (hr _)) (ih _)

variable (a : Network α n)
def read : Nat → Nat → Fin n → Mode → Hue → End n → End n → Wire α
  | 0,t,x,m,h,p,q => select .z .o (a t).bit m h (sign p q x) (sign p q (flip (a t) x))
  | d+1,t,x,m,h,p,q =>
    let k := count n d
    let ys := candidates a d (t+2^d) p q
    let w := ys.length*(k+k)+k
    splitAt (w+13) (splitAt w
      (between k (read d t x (next m) (spin m))
        (fun y => read d (t+2^d) y m (prep m h) p q) none ys)
      (select .z .o .z m (prep m h) (mark q.isSome p.isSome) 0)) idlePin

theorem indexed (d t : Nat) (x : Fin n) (m : Mode) (h : Hue) (p q : End n) :
    Reads (program a d t x m h p q) (read a d t x m h p q) := by
  induction d generalizing t x m h p q with
  | zero => exact short _ _ _ _ _
  | succ d ih =>
    rw [program,read,shortBody]
    have e := width (program a d t x (next m) (spin m))
      (fun y => program a d (t+2^d) y m (prep m h) p q) none
      (candidates a d (t+2^d) p q)
      (fun u w => length _ _ _ _ _ _ u w) (fun y => length _ _ _ y _ _ _ _)
    apply Shared.combine
    · rw [List.length_append,e,correction,thirteen]
    · apply Shared.combine e
      · exact traverse (fun u w => length _ _ _ _ _ _ u w) (fun y => length _ _ _ y _ _ _ _)
          (fun u w => ih _ _ _ _ u w) (fun y => ih _ y _ _ _ _) _ _
      exact short _ _ _ _ _
    exact filler _

def command (d t : Nat) (x z : Fin n) :=
  splitAt (count n d) (read a d t x 0 1 (some z) none) (fun _ => .z)

theorem atPin (d t : Nat) (x z : Fin n) (i : Nat) (e : i<(script a d t x z).length) :
    command a d t x z i=(script a d t x z)[i] := by
  have b : Reads (script a d t x z) (command a d t x z) :=
    Shared.combine (length ..) (indexed _ _ _ _ _ _ _ _) Shared.lastZero
  exact Option.some.inj ((b i e).symm.trans (List.getElem?_eq_getElem e))

end Rule30.Complexity.Uniform.Route.Permute.Link
