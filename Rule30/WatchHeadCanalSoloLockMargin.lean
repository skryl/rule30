import Rule30.WatchHeadCanalSoloLockExclusion

/-! The eastern marker reaches at most three cells into the
western margin of the 32-bit guard. It reaches all three at tick 11. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Lock
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 5500

def location (j : Int) (t : Nat) : Int :=
  if t<5 then j-32-22+↑t+↑(startup t)
  else j-33+↑((t-5)/11)-22+↑((t-5)%11)+↑(outgoing ((t-5)%11))

def referenceAt (j : Int) (t : Nat) := j+116+25*↑t

variable {x : Row} {j : Int}

theorem margin (j : Int) (t : Nat) :
    j-35+↑((t-5)/11) ≤ location j t := by
  have a : ∀r : Fin 5, 19≤r.val+startup r.val := by decide +kernel
  have b : ∀r : Fin 11,20≤r.val+outgoing r.val := by decide +kernel
  rw [location]
  split
  · have u : 19≤t+startup t := a ⟨t,by omega⟩
    omega
  have u : 20≤(t-5)%11+outgoing ((t-5)%11) := b ⟨(t-5)%11,by omega⟩
  omega

theorem earliest (h : Gate.Ready x j true) (t : Nat) :
    Departure (run x t) (location j t) (referenceAt j t) := by
  rw [location,referenceAt]
  split
  · have z := onset h (t:=t) (by assumption)
    rw [show j-32+148=j+116 by omega] at z
    exact z
  let n := (t-5)/11
  let r := (t-5)%11
  have d : 5+(11*n+r)=t := by unfold n r;omega
  have a : Present (run x 5) (j-33) true := h.launch
  have b : Present (run (run x 5) (11*n)) (j-33+↑n) true := by
    have e := a.repeat n
    rw [Steer.move,if_pos rfl,Int.one_mul] at e
    exact e
  have z := lane b (t:=r) (by unfold r;omega)
  rw [←run_add,←run_add,d] at z
  have e : Steer.wall (j-33+↑n+0+25*↑r)=Steer.wall (j+116+25*↑t) := by
    funext i
    unfold Steer.wall Steer.base;congr 2;omega
  refine ⟨?_,?_⟩
  · rw [←e];exact z.west
  rw [←e];exact z.start

theorem sharp (j : Int) : location j 11=j-35 := by
  rw [location,if_neg (by decide),show outgoing ((11-5)%11)=14 by decide]
  omega

theorem lower (h : Gate.Ready x j true) (t : Nat) (i : Int) (l : i≤j-36) :
    run x t i=Steer.wall (referenceAt j t) i :=
  (earliest h t).west _ (by have := margin j t;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Lock
