import Rule30.DoubleTapeProbeControl

/-! Independence of the material below the retained zero wire.
Until and including a selected test, the same lower program serves
every marker position which has not expired earlier. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank
open Ruler Receiver.Wave.Dispatch
set_option Elab.async false

variable {x y : Row} {r b c : Bool} {d e : Digit} {n m k : Nat}

theorem Ready.guard (h : Ready x r d b n) : x 11=true := by
  cases n with
  | zero => exact (h.1.2.2.1.1 0 (by decide)).trans (by decide)
  | succ n =>
    have t := Lane.early h.1.2 (-5) (by unfold Stride.Echo.point;omega)
    rw [Distance.high,if_neg (by decide)] at t
    exact t.trans (by decide)

theorem Ready.prefix (h : Ready x r d b n) :
    Fits (frame x 11) (-10) 10 (fixed (code r d b) 8) := by
  have ok : ∀ t, ∀ a : Digit, ∀ g, code t a g<2^8 ∧
      8≤Quick.clear (code t a g ||| (3415 <<< 8)) 20 9 ∧
      10≤Quick.clear (nine (code t a g) 8) 12 2 := by decide +kernel
  obtain ⟨l,a,v⟩ := ok r d b
  have p := Wheel.probe (w:=8) h.2 h.1.probe.1 l a v
  rw [show (-2:Int)-↑(8:Nat)= -10 by decide] at p
  intro i hi
  rw [p _ (by omega),panel,Nat.testBit_or,Nat.testBit_shiftLeft,
    decide_eq_false (by omega),Bool.false_and,Bool.or_false]

theorem Ready.quiet11 (h : Ready x r d b n) (f : Ready y r d b k)
    (same : ∀ j<11, x j=y j) (i : Int) (lt : i<0) :
    frame x 11 i=frame y 11 i := by
  by_cases a : -10≤i
  · have v := (h.prefix (i+10).toNat (by omega)).trans (f.prefix _ (by omega)).symm
    rwa [show (-10:Int)+↑(i+10).toNat=i by omega] at v
  apply light_cone
  intro j _ up
  by_cases u : j=11
  · rw [u,h.guard,f.guard]
  exact same _ (by omega)

theorem Ready.quiet16 (h : Ready x r d b n) (f : Ready y r d b k)
    (same : ∀ j<11, x j=y j) (i : Int) (lt : i< -8) :
    frame x 16 i=frame y 16 i := by
  by_cases u : i= -9
  · rw [u,h.early.2,f.early.2]
  by_cases v : i= -10
  · rw [v,h.early.1,f.early.1]
  rw [show 16=11+5 by decide,Ruler.add,Ruler.add y]
  apply light_cone
  intro j _ up
  exact h.quiet11 f same _ (by omega)

theorem Ready.quiet17 (h : Ready x false d b n) (f : Ready y false e c k)
    (same : ∀ j<11, x j=y j) (i : Int) (lt : i< -9) :
    frame x 17 i=frame y 17 i := by
  have e1 : d=e := by
    apply Fin.ext
    rw [←h.low.read,←f.low.read,value,value,same _ (by decide),same _ (by decide)]
  have e2 : b=c := h.high.symm.trans ((same _ (by decide)).trans f.high)
  subst e;subst c
  rw [show 17=16+1 by decide,Ruler.add,Ruler.add y]
  by_cases u : i= -10
  · rw [u,Rotor.tick,Rotor.tick,show (-10:Int)+1= -9 by decide,h.early.1,f.early.1,
      h.early.2,f.early.2]
    simp
  apply light_cone
  intro j _ up
  exact h.quiet16 f same _ (by omega)

theorem Ready.safe (h : Ready x false d b n) (f : Ready y false d b k)
    (a : m≤n) (v : m≤k) (same : ∀ j<11, x j=y j) (i : Int) (lt : i< -9) :
    frame x (duration m+17) i=frame y (duration m+17) i := by
  have eq : clearEast x=clearEast y := by
    funext j
    rw [clearEast,clearEast]
    split
    · exact same _ (by omega)
    rfl
  have z (j : Int) (lo : j<11) :
      frame x (duration m) j=frame y (duration m) j := by
    rw [h.1.west a _ (Nat.le_refl _) _ lo,f.1.west v _ (Nat.le_refl _) _ lo,eq]
  obtain ⟨_,_,p,_⟩ := h.advance a
  obtain ⟨_,_,q,_⟩ := f.advance v
  rw [Ruler.add,Ruler.add y]
  exact p.quiet17 q z _ lt

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank
