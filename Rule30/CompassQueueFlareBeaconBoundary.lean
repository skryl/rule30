import Rule30.CompassQueueFlareBeaconEdit

/-! Limits of the particular relay geometry. For either Beacon
ray a phase-18 wall at the contact forces a specific second
initial cell below the ray. The two required values disagree. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
open Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)

def lifted (b : Bool) := 4*high b+(if b then 2 else 3)

variable (k : Nat) (b : Bool)

set_option maxRecDepth 22000 in
theorem liftedCycle : Ray.walk (lifted b) 4096=lifted b := by
  cases b <;> exact Fast.Film.verify (w:=27) (n:=13) (by decide +kernel)

set_option maxRecDepth 22000 in
theorem liftedEnd : Ray.walk (lifted b) (ticks k)=4*final b+3 := by
  have p (n : Nat) : Ray.walk (lifted b) (4096*n)=lifted b := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ,add,ih,liftedCycle]
  rw [show ticks k=4096*(1+2*Queue.body (zeros k))+2962 by unfold ticks;omega,add,p]
  cases b <;> exact Fast.Film.verify (w:=27) (n:=13) (by decide +kernel)

theorem forced {x : Row} {a : Int} (g : Top x a (high b))
    (h : Base (run x (ticks k)) (a+↑(ticks k)) 18) :
    x (a-2)=(!b) := by
  have v := g.run (ticks k)
  rw [arrived] at v
  have z : Top (frame x (ticks k)) (a-2) (Ray.walk (lifted b) (ticks k)) := by
    rw [liftedEnd]
    intro i
    match i with
    | 0 =>
      rw [frame,h _ (by omega),show (18:Int)+(a-2+↑(0:Nat)+↑(ticks k)-(a+↑(ticks k)))=16 by omega]
      cases b <;> decide
    | 1 =>
      rw [frame,h _ (by omega),show (18:Int)+(a-2+↑(1:Nat)+↑(ticks k)-(a+↑(ticks k)))=17 by omega]
      cases b <;> decide
    | j+2 =>
      rw [show a-2+↑(j+2:Nat)=a+↑j by omega,v,
        show j+2=2+j by omega,←Nat.testBit_shiftRight]
      rw [show (4*final b+3)>>>2=final b by cases b <;> decide]
  have r : ∀ i≥a+25,x i=false := by
    intro i l
    have e := g (i-a).toNat
    rw [show a+↑(i-a).toNat=i by omega] at e
    rw [e]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show high b<2^25 by cases b <;> decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have u := Rejoin.rewind r z 0
  rw [Int.natCast_zero,Int.add_zero] at u
  rw [u]
  cases b <;> rfl

theorem different (m : Nat) :
    West.launchRow k m b (West.origin k m-2)=(!b) := by
  apply forced k b (West.highRay k m b)
  rw [West.arrival,West.origin,Int.sub_add_cancel]
  exact West.base k m b

theorem incompatible {x y : Row} {a : Int}
    (u : Top x a (high false)) (v : Top y a (high true))
    (g : ∀ i<a,x i=y i) :
    ¬(Base (run x (ticks k)) (a+↑(ticks k)) 18 ∧
      Base (run y (ticks k)) (a+↑(ticks k)) 18) := by
  rintro ⟨l,r⟩
  have z := g (a-2) (by omega)
  rw [forced k false u l,forced k true v r] at z
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
