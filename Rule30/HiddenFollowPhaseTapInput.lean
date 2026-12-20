import Rule30.HiddenFollowPhaseTapReturn

/-!
The same background works for all inputs and all future returns.
It repeats 34 copies of command one, with the required phase
advance from copy to copy. The finite eastern word contains the
three source operands and the constant bridge.
-/
namespace Rule30.HiddenFollow.Phase.Tap
open HiddenTile
open Loop.Refire (East)
open Ruler (frame)

def background (p k : Nat) :=
  (body true (p+13*(k/1194))).testBit (1193-k%1194)

def load (a b c : Bool) : Row := fun i =>
  if i< -1737 then background 3 (-1738-i).toNat
  else (Bridge.word a b c).testBit (i+1737).toNat

theorem scroll (p k : Nat) :
    background p (k+1194)=background (p+13) k := by
  rw [background,background,show (k+1194)%1194=k%1194 by omega,
    show p+13*((k+1194)/1194)=p+13+13*(k/1194) by omega]

theorem periodic (p k : Nat) : background p (k+40596)=background p k := by
  rw [background,background,body,body,
    show (k+40596)%1194=k%1194 by omega,
    show (p+13*((k+40596)/1194))%34=(p+13*(k/1194))%34 by omega]

theorem west (a b c : Bool) (i : Int) (l : i< -1737) :
    load a b c (i-40596)=load a b c i := by
  rw [load,load,if_pos (by omega),if_pos l,
    show (-1738-(i-40596)).toNat=(-1738-i).toNat+40596 by omega,periodic]

set_option exponentiation.threshold 1800 in
theorem east (a b c : Bool) (i : Int) (l : 44≤i) : load a b c i=false := by
  rw [load,if_neg (by omega)]
  have d := Nat.mod_eq_of_lt (Bridge.size a b c)
  rw [←d,Nat.testBit_mod_two_pow,decide_eq_false (by omega),Bool.false_and]

theorem supply {x : Row} {j : Int} {p : Nat}
    (e : ∀ i<j, x i=background p (j-1-i).toNat) :
    Supply x j p := by
  intro n
  induction n generalizing j p with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_succ,Cold]
    have l : span true=1194 := rfl
    refine ⟨fun i m => ?_,ih ?_⟩
    · have z : (j-1-(j-↑(span true)+↑i)).toNat=1193-i := by omega
      rw [e _ (by omega),background,z,show (1193-i)/1194=0 by omega,
        show 1193-(1193-i)%1194=i by omega,Nat.mul_zero,Nat.add_zero]
    intro i m
    rw [e _ (by omega),show (j-1-i).toNat=(j-↑(span true)-1-i).toNat+1194 by omega,scroll]

theorem loaded (a b c : Bool) :
    East (load a b c) (-1737) (Bridge.word a b c) ∧ Supply (load a b c) (-1737) 3 := by
  constructor
  · intro i
    rw [load,if_neg (by omega),show (-1737+↑i+1737:Int).toNat=i by omega]
  apply supply
  intro i l
  rw [load,if_pos l]
  rfl

theorem boot {x : Row} {a b c : Bool}
    (h : East x (-1737) (Bridge.word a b c)) (r : Supply x (-1737) 3) :
    Ready (frame x 1909) (-2931) (!((a || b) && c)) := by
  obtain ⟨g,u,f⟩ := Bridge.launch h
  have z := (r.wait g f).arrive u
  have w : ∀ d : Bool, 1409+12*d.toNat+(start (Bridge.enter d)+1)=1909 := by decide
  have v : ∀ d, value (Bridge.enter d)=(!d) := by decide
  rw [←Ruler.add,w,v] at z
  exact z

end Rule30.HiddenFollow.Phase.Tap
