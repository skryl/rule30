import Rule30.WatchHeadRatesDecode

/-!
Causal comparisons. At any visit change only the site written
in the upper pair on the preceding visit. Changing Q reverses
the immediate lower choice. Changing R reverses the choice one
visit later. No edits are used in the ordinary run.
-/
namespace Rule30.HeadRates
open HeadSplit (put)
open Ruler (frame)

def shift (v : Row) (j : Int) : Row := fun i => v (i+j)

private theorem moved (v : Row) (j : Int) (t : Nat) :
    run (shift v j) t=shift (run v t) j := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [run,ih,run]
    funext i
    rw [step,shift,shift,shift,shift,step,show i-1+j=i+j-1 by omega,
      show i+1+j=i+j+1 by omega]

def previous (b : Bits) : Int := if b.s then -24 else -23

def change (v : Row) (j : Int) (b : Bits) := put v (previous b+j) (!v (previous b+j))

def Bits.reverse (b : Bits) : Bits :=
  if b.s then {b with q:=!b.q} else {b with r:=!b.r}

private theorem exchange (b : Bits) (i : Fin 26) :
    b.reverse.word.testBit i.val =
      if -26+↑i.val=previous b then !(b.word.testBit i.val) else b.word.testBit i.val := by
  cases b
  decide +revert +kernel

variable {v m : Row} {j : Int} {b : Bits}

theorem substitute (h : Port (shift v j) m b) :
    Port (shift (change v j b) j) m b.reverse := by
  constructor
  · intro i hi
    rw [exchange b ⟨i,hi⟩,h.group _ hi,shift,shift,change,put]
    by_cases a : -26+↑i=previous b
    · simp [a]
    rw [if_neg a,if_neg (by omega)]
  intro i hi
  have g : previous b<0 := by unfold previous;split <;> decide
  rw [shift,change,put,if_neg (by omega)]
  exact h.high i hi

theorem advances (h : Port (shift v j) m b) :
    Port (shift (run v 736) (j+736)) m b.next := by
  have f : frame (shift v j) 736=shift (run v 736) (j+736) := by
    funext i
    rw [frame,moved,shift,shift,show i+↑(736:Nat)+j=i+(j+736) by omega]
  rw [←f]
  exact command h

theorem at_port (h : Port (shift v j) m b) : raw v j=b := by
  have f := read h
  simp only [raw,shift] at f
  simpa only [raw,show ∀ i : Int, 0-i+j=j-i by intro;omega] using f

theorem responsive (h : Port (shift v j) m b) :
    let w := change v j b
    let u := raw (run v 736) (j+736)
    let z := raw (run w 736) (j+736)
    if b.s then
      z.x=(!u.x) ∧ z.y=(!u.y) ∧ z.r=u.r
    else
      z.x=u.x ∧ z.y=u.y ∧ z.q=u.q ∧ z.pick=(!u.pick) ∧
      (raw (run w 1472) (j+1472)).x=(!(raw (run v 1472) (j+1472)).x) ∧
      (raw (run w 1472) (j+1472)).y=(!(raw (run v 1472) (j+1472)).y) := by
  dsimp only
  rw [at_port (advances h),at_port (advances (substitute h)),
    show 1472=736+736 by decide,run_add,run_add,
    show j+1472=j+736+736 by omega,
    at_port (advances (advances h)),at_port (advances (advances (substitute h)))]
  have g : ∀ x y q r s : Bool, let a := Bits.mk x y q r s
    let c := a.reverse
    if s then c.next.x=(!a.next.x) ∧ c.next.y=(!a.next.y) ∧ c.next.r=a.next.r
    else c.next.x=a.next.x ∧ c.next.y=a.next.y ∧ c.next.q=a.next.q ∧
      c.next.pick=(!a.next.pick) ∧ c.next.next.x=(!a.next.next.x) ∧
      c.next.next.y=(!a.next.next.y) := by decide +kernel
  exact g b.x b.y b.q b.r b.s

end Rule30.HeadRates
