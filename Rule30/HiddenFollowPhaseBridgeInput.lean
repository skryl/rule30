import Rule30.HiddenFollowPhaseBridgeProduct

/-!
One finite loading procedure for the combined orbit. Nothing west
of the last record is constrained. The eastern source and all command
placements are independent of the values they will compute.
-/
namespace Rule30.HiddenFollow.Phase.Bridge
open HiddenTile
open Loop.Refire (East)
open Ruler (frame)

def source (x : Row) (a b c : Bool) : Row := fun i =>
  if -1737≤i then (word a b c).testBit (i+1737).toNat else x i

def load (x : Row) (a b c f : Bool) (u : List (Bool × Bool)) :=
  place (source x a b c) (-1737) 3 (commands f u)

variable {x : Row} {a b c f : Bool} {u : List (Bool × Bool)}

theorem loaded (x : Row) (a b c f : Bool) (u : List (Bool × Bool)) :
    let y := load x a b c f u
    East y (-1737) (word a b c) ∧ Cold y (-1737) 3 (commands f u) := by
  refine ⟨fun i => ?_,cold _ _ _ _⟩
  rw [load,untouched _ _ _ _ _ (.inr (by omega)),source,if_pos (by omega),
    show (-1737+↑i+1737:Int).toNat=i by omega]

theorem inputs (h : East x (-1737) (word a b c)) (r : Cold x (-1737) 3 (commands f u)) :
    x 13=a ∧ x (-133)=b ∧ x (-400)=c ∧ x (-2097)=(!f) := by
  obtain ⟨g,k,l⟩ := Loop.Refire.Station.inputs (upper h)
  have v : Cold x (-1737) 3 ((!f)::(!(!f))::false::false::compile u) := by
    simpa [commands,head] using r
  have s := v.slot.1 1671 (by decide)
  rw [bit,show bias 3=false by decide,Bool.xor_false] at s
  exact ⟨g,k,l,s⟩

theorem west (x : Row) (a b c f : Bool) (u : List (Bool × Bool)) (i : Int)
    (l : i< -5442-5736*↑u.length) : load x a b c f u i=x i := by
  have w := (measure false f u).1
  rw [load,untouched _ _ _ _ _ (.inl (by omega)),source,if_neg (by omega)]

set_option exponentiation.threshold 1800 in
theorem size : ∀ a b c, word a b c<2^1781 := by decide +kernel

set_option exponentiation.threshold 1800 in
theorem east (x : Row) (a b c f : Bool) (u : List (Bool × Bool)) (i : Int)
    (l : 44≤i) : load x a b c f u i=false := by
  rw [load,untouched _ _ _ _ _ (.inr (by omega)),source,if_pos (by omega)]
  have d : word a b c%2^1781=word a b c := Nat.mod_eq_of_lt (size a b c)
  rw [←d,Nat.testBit_mod_two_pow,decide_eq_false (by omega),Bool.false_and]

theorem replay (x : Row) (a b c f : Bool) (u : List (Bool × Bool)) :
    let y := load x a b c f u
    run y 155 0=(a || b) ∧ run y 375 0=(run y 155 0 && c) ∧
    ∃ t : Nat, t+34*dot u=4213+34*(run y 375 0 && f).toNat+4342*u.length ∧
      let j : Int := -5442-5736*↑u.length
      let p := 55+78*u.length
      (∀ i<t, Border (frame y i) j (p+i)) ∧
      ¬Border (frame y t) j (p+t) ∧ State.low.On (frame y t) j := by
  obtain ⟨h,r⟩ := loaded x a b c f u
  obtain ⟨g,k,t,l,v⟩ := product h r
  exact ⟨g,k,t,l,v.1,fun z => v.2.1.breaks (z.rephase v.2.2),v.2.1⟩

end Rule30.HiddenFollow.Phase.Bridge
