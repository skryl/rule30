import Rule30.PentaTollSwiftWakeThirdPhase

/-!
Three ordinary bits at a five-tick spacing. The first two determine
the borrow for the third. The raw forcing bit four ticks before
each sample is exactly that borrow. A nearby NOR column announces
zero without a comparison across the long distance between digits.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
open ZeroReturn Carrier
set_option Elab.async false
set_option maxHeartbeats 2100000

def beat (m : Nat) := 16847006+5*m

def value (a b c : Bool) := a.toNat+2*b.toNat+4*c.toNat
def reg (y : Nat → Row) (t : Nat) := value (y t 91) (y t 114) (y t 842465)

def fold (a b c d e z : Bool) :=
  !(e || !(d || !(c || !(b || !(a || z)))))

def Truth (a b h u h' f : Bool) (e : Bool) (m : Nat) :=
  (value a b h+m)%8=4*e.toNat ∧
  u=(!(a || b)) ∧ h'=(h ^^ u) ∧ (f=true ↔ value a b h=0)

def pattern (e z : Bool) (m : Nat) :=
  let t := beat m
  let f := fold (high e (t-4)) (high e (t-3)) (high e (t-2)) (high e (t-1)) (high e t) z
  Truth ((lane 20 63550).bit t) ((lane 20 1006632).bit t) (high e t)
    ((lane 20 107781).bit (t-4)) (high e (t+5)) f e m

theorem table (e z : Bool) (m : Nat) : pattern e z m := by
  have check : ∀ e z : Bool,∀ i : Fin 8,pattern e z i.val := by
    unfold pattern Truth
    decide +kernel
  have g := check e z ⟨m%8,by omega⟩
  simp only [pattern,Truth,high,channel,lane] at g ⊢
  unfold beat at g ⊢
  obtain ⟨a,b,h,u⟩ := g
  have x : (16847006+5*(m%8))%20=(16847006+5*m)%20 := by omega
  have p : (16847006+5*(m%8)-4)%20=(16847006+5*m-4)%20 := by omega
  have v (i : Nat) (l : i≤4) :
      (16847006+5*(m%8)-i+39)%40=(16847006+5*m-i+39)%40 := by omega
  have o := v 0 (by decide)
  rw [Nat.sub_zero,Nat.sub_zero] at o
  have r : (16847006+5*(m%8)+5+39)%40=(16847006+5*m+5+39)%40 := by omega
  simp only [x,p,o,r,v 4 (by decide),v 3 (by decide),v 2 (by decide),v 1 (by decide)] at a b h u
  exact ⟨by omega,b,h,u⟩

variable {y : Nat → Row} {e : Bool} {s t : Nat}

theorem Aligned.nor (g : Aligned y e s) (l : s+4<t) :
    y (t+1) 842466=fold (high e (t-4)) (high e (t-3)) (high e (t-2))
      (high e (t-1)) (high e t) (y (t-4) 842466) := by
  have a (r : Nat) (v : s<r) : y (r+1) 842466=(!(high e r || y r 842466)) := by
    rw [(g r (by omega)).2.2.2.2.2.2.2,g.copied v]
  have d (r : Nat) (v : s+1<r) : y r 842466=(!(high e (r-1) || y (r-1) 842466)) := by
    simpa [show r-1+1=r by omega] using a (r-1) (by omega)
  rw [a _ (by omega),d _ (by omega),d _ (by omega),d _ (by omega),d _ (by omega)]
  rfl

theorem Aligned.truth (g : Aligned y e s) (m : Nat) (l : s+4<beat m) :
    let t := beat m
    Truth (y t 91) (y t 114) (y t 842465) (y (t-4) 842461)
      (y (t+5) 842465) (y (t+1) 842466) e m := by
  dsimp only
  have h := g (beat m) (by omega)
  rw [h.1,h.2.1,g.copied (by omega),(g (beat m-4) (by omega)).2.2.1,
    g.copied (by omega),g.nor l]
  exact table e _ _

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
