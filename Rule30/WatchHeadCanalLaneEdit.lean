import Rule30.WatchHeadCanalLaneLost

/-! Separate single-cell interventions at the live original head
or the generated parent. Either reverses the later child and removes
every marked parse there. This does not by itself bound earlier
changes in the western receiver. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
open Ruler (frame)
open Fast (Clock)

theorem High.absolute {x : Row} {a : Int} {t u z : Nat} (h : High (Ruler.frame x t) a u z) :
    High (Rule30.run x t) (a+↑t) u z := by
  intro i
  rw [←h,Ruler.frame,show a+↑t+↑i=a+↑i+↑t by omega]

theorem High.change {x : Row} {a : Int} {t z j : Nat} (h : High x a t z) (l : j<21) :
    High (flip x (a+↑j)) a t (z ^^^ 2^j) := by
  intro i
  rw [flip,trial,h,h,body,body,body,Nat.testBit_xor,Nat.testBit_two_pow,if_pos l]
  by_cases e : i=j
  · rw [e,if_pos rfl,if_pos l,decide_eq_true rfl,Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]

def edit (m n r t : Nat) := flip (run (board m n true) t) ((live m n).tap r+↑t)

def damage (m n r t d : Nat) : Row := fun i => run (edit m n r t) d (i+↑(T m))

variable (m n : Nat)

theorem contrast {t d r : Nat} (l : t+d=T m) :
    Rightmost (damage m n r t d) ((live m n).row 3545) ((live m n).tap r) := by
  have h : Rightmost (edit m n r t) (run (board m n true) t) ((live m n).tap r+↑t) := by
    constructor
    · rw [edit,flip,trial,if_pos rfl];simp
    intro i g
    rw [edit,flip,trial,if_neg (by omega)]
  have q := h.after d
  rw [←run_add,l,show (live m n).tap r+↑t+↑d=(live m n).tap r+↑(T m) by omega] at q
  have e : (live m n).row 3545=frame (board m n true) (T m) := rfl
  rw [e]
  exact ⟨q.1,fun i g => q.2 _ (by omega)⟩

theorem unmarked {t d r : Nat} (l : t+d=T m) (g : r=1 ∨ r=7 ∨ r=10) :
    ¬(live m n).Mark 2 1 (damage m n r t d) :=
  lost (n:=3545) (by rw [age]) g (contrast m n l)

def parent (m : Nat) := P m*409
def lag (m : Nat) := P m*3136

theorem split : parent m+lag m=T m := by unfold parent lag T;omega

set_option exponentiation.threshold 40000
set_option maxHeartbeats 2000000
set_option Elab.async false

private theorem fromParent :
    valid 0x9911 ∧ seen 0x9911 span 0x9911 ∧ seen 0x9911 19584 0x9ab0 := by decide +kernel

private theorem fromOrigin :
    valid 0xcdf3e ∧ seen 0xcdf3e span 0xcdf3e ∧ seen 0xcdf3e 26946 0x214e8 := by decide +kernel

theorem removeParent :
    run (edit m n 7 (parent m)) (lag m) (station m n+13)=false ∧
    ¬(live m n).Mark 2 1 (damage m n 7 (parent m) (lag m)) := by
  refine ⟨?_,unmarked m n (split m) (by decide)⟩
  have b := ((seedHigh m n).sample m 409 0 (by decide) (by decide)
    points.2.2.2.2.2.2.1).absolute.change (j:=7) (by decide)
  have h : High (edit m n 7 (parent m)) (root m n+↑(parent m)) 0 0x9911 := by
    rw [edit,(pins m n).2.2.1,show root m n+7+↑(parent m)=root m n+↑(parent m)+↑(7:Nat) by omega]
    exact b
  have q := (h.reading fromParent.1 fromParent.2.1 m 3136 1
    (by decide) (by decide) fromParent.2.2).absolute 0
  rw [←lag,show root m n+↑(parent m)+↑(lag m)+↑(0:Nat)=station m n+13 by
      unfold root;have := split m;omega] at q
  exact q.trans (by decide +kernel)

theorem removeOrigin :
    run (edit m n 1 0) (T m) (station m n+13)=false ∧
    ¬(live m n).Mark 2 1 (damage m n 1 0 (T m)) := by
  refine ⟨?_,unmarked m n (by omega) (by decide)⟩
  have h : High (edit m n 1 0) (root m n) 0 0xcdf3e := by
    rw [edit,(pins m n).1,Int.natCast_zero,Int.add_zero]
    exact (seedHigh m n).change (j:=17) (by decide)
  have q := (h.reading fromOrigin.1 fromOrigin.2.1 m 3545 1
    (by decide) (by decide) fromOrigin.2.2).absolute 0
  rw [←T,show root m n+↑(T m)+↑(0:Nat)=station m n+13 by unfold root;omega] at q
  exact q.trans (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
