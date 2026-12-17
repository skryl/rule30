import Rule30.HiddenSparkFirst

/-!
A generated bit at tick two is the sole remaining difference
between the corresponding active and sleeping installations.
-/
namespace Rule30.HiddenSpark
open HiddenTile HiddenTile.Relay
open Ruler (frame)

theorem sum (w : Data) (a b : Bool) :
    run (seed w a b) 9 138=(a ^^ b) := by
  have z := evolve (header w a b) 9 129 (by decide)
  have q : (play (packed a b) 9).testBit 129=(a ^^ b) := by cases a <;> cases b <;> decide +kernel
  exact z.trans q

theorem carry (w : Data) (a b : Bool) :
    run (seed w a b) 13 138=(a && b) := by
  have z := evolve (header w a b) 13 125 (by decide)
  have q : (play (packed a b) 13).testBit 125=(a && b) := by cases a <;> cases b <;> decide +kernel
  exact z.trans q

theorem generated (w : Data) (a b : Bool) :
    frame (seed w a b) 2 129=(!a) := by
  have z := evolve (header w a b) 2 129 (by decide)
  have q : (play (packed a b) 2).testBit 129=(!a) := by cases a <;> cases b <;> decide +kernel
  exact z.trans q

theorem only (w : Data) (a b : Bool) (i : Int) (l : i≠129) :
    frame (seed w a b) 2 i=frame (seed w (!a) b) 2 i := by
  by_cases h : 124≤i ∧ i<129
  · have q : ∀ a b : Bool, ∀ j : Fin 5,
        (play (packed a b) 2).testBit (124+j.val) =
        (play (packed (!a) b) 2).testBit (124+j.val) := by decide +kernel
    have e := q a b ⟨(i-124).toNat,by omega⟩
    dsimp only at e
    have u := evolve (header w a b) 2 (124+(i-124).toNat) (by omega)
    have v := evolve (header w (!a) b) 2 (124+(i-124).toNat) (by omega)
    rw [show (0:Int)+↑(124+(i-124).toNat:Nat)=i by omega] at u v
    exact u.trans (e.trans v.symm)
  apply light_cone
  intro j g f
  simp [seed,stencil,show j≠128 by omega,show j≠129 by omega]

theorem invert (w : Data) (a b : Bool) :
    put (frame (seed w a b) 2) 129 a=frame (seed w (!a) b) 2 := by
  funext i
  by_cases l : i=129
  · simp [l,put,generated]
  rw [put,if_neg l,only _ _ _ _ l]

def pulseSite (m : Nat) : Int := 131+10*↑m

theorem control (m : Nat) (w : Data) (a b : Bool) :
    run (input m w a b) 2 (pulseSite m)=(!a) ∧
    put (run (input m w a b) 2) (pulseSite m) a=run (input m w (!a) b) 2 := by
  constructor
  · rw [input,moved,pulseSite,Int.add_sub_cancel]
    exact generated w a b
  funext i
  rw [put,input,input,moved,moved]
  have e := congrFun (invert w a b) (i-10*↑m-2)
  rw [put,frame,frame,show i-10*↑m-2+↑(2:Nat)=i-10*↑m by omega] at e
  simpa only [show i-10*(m:Int)-2=129 ↔ i=pulseSite m by unfold pulseSite;omega] using e

theorem off (m : Nat) (w : Data) (t : Nat) :
    ¬hit (run (put (run (input m w true true) 2) (pulseSite m) true) t) := by
  rw [(control _ _ _ _).2,←run_add]
  exact silent _ _ (by decide) _

end Rule30.HiddenSpark
