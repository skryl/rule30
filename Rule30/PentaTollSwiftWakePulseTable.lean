import Rule30.PentaTollSwiftWakePulsePath

/-!
During each target visit, one recurring sequence of updates
implements all eight input combinations. The four-cell observer
sees every drive and target on these dates and the very next
target bit. It never selects a date or samples the remote controls.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
open Carrier ZeroReturn Ring
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {x : Row} {c : State} (b : Bank x c)

def Table (d i t : Nat) (u v w : Bool) :=
  ∀ f : Nat → Bool, ∃ m,m<8 ∧
    let s := t+gap i*m
    let j := path s
    let y := run (move x d)
    let h := evaluate u v w (f 0) (f 1)
    Visit b d (i+2) s ∧ (∀ k,k<3 → b.read (i+k) s=f k) ∧ Gate b i s u v w f ∧
    y s (j-2)=h ∧ y s (j-1)=false ∧ y s j=f 2 ∧ y s (j+1)=true ∧
    y (s+1) (path (s+1))=(h ^^ f 2) ∧ (h=true → Sensitive b i s f)

theorem complete (g : Budget c) (d i : Nat) :
    ∃ t u v w,epoch b d (i+2)≤t ∧ t<epoch b d (i+2)+gap i ∧
      Series b i t u v w ∧ Table b d i t u v w := by
  let a := epoch b d (i+2)
  have q := (early b g d (i+2)).2
  rw [quadruple i] at q
  have r : ready b (i+2)≤a := by unfold a;omega
  obtain ⟨t,u,v,w,p,h,z⟩ := recurring b i a
  rw [Nat.max_eq_left r] at h
  refine ⟨t,u,v,w,p,h,z,?_⟩
  intro f
  have starts (k : Nat) (v : k<3) : (b.cell (i+k)).tick≤t := by
    have e : ready b (i+k)≤t := by
      by_cases m : k=2
      · rw [m];exact z.1
      exact Nat.le_trans (clockOrder b (by omega)) z.1
    unfold ready at e;omega
  obtain ⟨m,l,inputs⟩ := b.block i t 3 starts f
  let s := t+gap i*m
  have ml : m<8 := l
  have ms := Nat.mul_le_mul_left (gap i) (show m≤7 by omega)
  have f0 : a≤s := Nat.le_trans p (Nat.le_add_right _ _)
  have p0 : s+1<2*a := by
    have gp : 0<gap i := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    unfold a at p h ⊢
    unfold s
    omega
  have y : Visit b d (i+2) s := ⟨f0,by unfold a at p0;omega⟩
  have yn : Visit b d (i+2) (s+1) := ⟨Nat.le.step f0,p0⟩
  have e : b.drive (i+2) s=evaluate u v w (b.read i s) (b.read (i+1) s) := z.2 m
  have rl := Nat.le_trans r f0
  have op := operation b rl e inputs
  have a0 : (b.cell (i+2)).tick≤s := by unfold ready at rl;omega
  have atCell := reading b g y 0
  have nextCell := reading b g yn 0
  simp only [Int.add_zero] at atCell nextCell
  have driver : b.drive (i+2) s=evaluate u v w (f 0) (f 1) := op.1
  refine ⟨m,ml,y,inputs,op,?_,?_,atCell.trans (inputs 2 (by decide)),
    (reading b g y 1).trans (rail b rl),?_,fun on => sensitivity b a0 (driver.trans on) inputs⟩
  · rw [show path s-2=path s+(-2) by omega,reading b g y (-2),
      show (b.cell (i+2)).site+(-2)=(b.cell (i+2)).site-2 by omega]
    exact driver
  · rw [show path s-1=path s+(-1) by omega,reading b g y (-1),
      show (b.cell (i+2)).site+(-1)=(b.cell (i+2)).site-1 by omega]
    exact op.2.1
  rw [nextCell]
  change b.read (i+2) (s+1)=_
  rw [b.update _ _ a0,driver,show b.read (i+2) s=f 2 from inputs 2 (by decide)]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
