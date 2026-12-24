import Rule30.CouplerStripeSwitchTowerSearch

/-! Each earlier clock provides both a starting point and an
input-independent upper distance to the next one. -/
namespace Rule30.WriteChain.Switch.Tower
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Clock (bound)

structure Site where
  pos : Int
  time : Nat

def span (n : Nat) := 7*2^n

theorem grows (n : Nat) : span (n+1)=span n+span n := by
  rw [span,span,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

theorem positive (n : Nat) : 0<span n := Nat.mul_pos (by decide) (Nat.two_pow_pos _)

def rise (x : Row) (q : Nat) (a : Site) : Site :=
  let g := skip x q a.pos a.time
  ⟨a.pos+↑g+1,a.time+q*g⟩

def site (x : Row) (i : Int) : Nat → Site
  | 0 => ⟨i,1900⟩
  | n+1 => rise x (span (n+1)) (site x i n)

def width : Nat → Nat
  | 0 => 0
  | n+1 => width n+bound (span (n+1))

theorem monotone {n m : Nat} (h : n≤m) : width n≤width m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step a ih => rw [width];omega

variable {x : Row} {i : Int}

def Root (x : Row) (i : Int) := Mark x i 1900 7

theorem Root.atRank (h : Root x i) (n : Nat) :
    let a := site x i n
    Mark x a.pos a.time (span n) ∧
      i+↑n≤a.pos ∧ a.pos≤i+↑(width n) ∧ 1900≤a.time := by
  induction n with
  | zero => exact ⟨h,by simp [site],by simp [site,width],Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := ih
    have f := a.next
    change skip _ _ _ _ < _ ∧ _ at f
    rw [←grows] at f
    rw [site,width]
    exact ⟨f.2,by unfold rise;dsimp;omega,by unfold rise;dsimp;omega,by unfold rise;dsimp;omega⟩

theorem position (x : Row) (i : Int) (n : Nat) :
    (site x i n).pos<(site x i (n+1)).pos := by
  rw [site,rise]
  dsimp
  omega

theorem times (x : Row) (i : Int) (n : Nat) :
    (site x i n).time≤(site x i (n+1)).time := by
  rw [site,rise]
  dsimp
  omega

theorem comparison {a b : Lane} {n : Nat} (h : Empty a b n) (o : Occupied a b n) :
    Root (entries a b) (mark a n) := active (fun _ t => earliest h o t)

theorem near (n : Nat) : Root (compare 0 n) 57 := active (immediate n).1
theorem far (n : Nat) : Root (slow n) (offset n+237) := active (delayed n).1

end Rule30.WriteChain.Switch.Tower
