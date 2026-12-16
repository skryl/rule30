import Rule30.CyclicScanHornRepairWave

/-! An unedited orbit, or a single intervention and uninterrupted Rule 30 evolution in both directions from it. No new row, commands or extra data are supplied at subsequent visits. -/
namespace Rule30.CyclicScan.HornRepair
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine hiding yes blank
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key Mode Edit Test
set_option Elab.async false

def readTime (k : Nat) := period*(7*k)
def writeTime (k : Nat) := period*(7*k+3)
def dateAt (k : Nat) := anchor (7*k+4)
def picture (x : Row) (p : Nat) (s : Test) (t : Nat) : Row :=
  match s with
  | clean _ => run x t
  | patch e =>
    let u := writeTime (atPop p e)
    if t<u then run x t else run (switch e (run x u)) (t-u)

def stage (x : Row) (p : Nat) (s : Test) (n : Nat) := picture x p s (period*n)

def actOn (p : Nat) (s : Test) (k : Nat) (x : Row) :=
  match s with
  | clean _ => x
  | patch e => if k=atPop p e then switch e x else x

variable (x : Row) (p : Nat) (s : Test) (k n : Nat)

theorem uninterrupted (t d : Nat)
    (h : ∀e,s=patch e → writeTime (atPop p e)≤t ∨ t+d<writeTime (atPop p e)) :
    picture x p s (t+d)=run (picture x p s t) d := by
  cases s with
  | clean b => exact run_add x t d
  | patch e =>
    simp only [picture]
    rcases h e rfl with l|l
    · rw [if_neg (by omega),if_neg (by omega),
        show t+d-writeTime (atPop p e)=t-writeTime (atPop p e)+d by omega,run_add]
    rw [if_pos l,if_pos (by omega),run_add]

theorem begins : stage x p s 0=x := by
  cases s with
  | clean b => rfl
  | patch e =>
    simp only [stage,picture,Nat.mul_zero,if_pos (show 0<writeTime (atPop p e)
      by unfold writeTime period;omega)]
    rfl

theorem between (t : Nat) (h : t<period) :
    picture x p s (period*n+t)=run (stage x p s n) t := by
  apply uninterrupted
  intro e _
  unfold writeTime period at *
  omega

theorem entry (d : Nat) (h : d<3) :
    stage x p s (7*k+d)=orbit (stage x p s (7*k)) d := by
  rw [stage,Nat.mul_add]
  apply uninterrupted
  intro e _
  unfold writeTime period
  omega

theorem exit (d : Nat) (h : d≤3) :
    stage x p s (7*k+4+d)=orbit (stage x p s (7*k+4)) d := by
  rw [stage,Nat.mul_add]
  apply uninterrupted
  intro e _
  unfold writeTime period
  omega

theorem rawPost (t u d : Nat) (b : t=u+d) (h : t=writeTime k) (a : u=readTime k) :
    picture x p s t=actOn p s k (run (picture x p s u) d) := by
  cases s with
  | clean z => rw [actOn,b];exact uninterrupted x p (clean z) u d (by intro e f;contradiction)
  | patch e =>
    rw [actOn]
    split
    · rename_i h'
      subst k
      have q : u<t := by unfold writeTime readTime period at *;omega
      simp only [picture,←h,if_neg (Nat.lt_irrefl _),Nat.sub_self,if_pos q]
      rw [←run_add,←b]
      rfl
    rw [b]
    refine uninterrupted x p (patch e) u d ?_
    intro f z
    have v := Test.patch.inj z
    subst f
    unfold writeTime readTime period at *
    omega

theorem post :
    stage x p s (7*k+3)=actOn p s k (orbit (stage x p s (7*k)) 3) :=
  rawPost x p s k (period*(7*k+3)) (period*(7*k)) (period*3) (Nat.mul_add _ _ _) rfl rfl

theorem resumed :
    stage x p s (7*k+4)=run (stage x p s (7*k+3)) period := by
  rw [stage,show 7*k+4=7*k+3+1 from rfl,Nat.mul_succ]
  apply uninterrupted
  intro e _
  unfold writeTime period
  omega

end Rule30.CyclicScan.HornRepair
