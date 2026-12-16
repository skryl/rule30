import Rule30.BobbinGuardScan
import Rule30.WatchHeadCanalWitness

/-! Seven blank sites immediately east of a rank tap cannot be
recovered at high ranks inside a fixed finite Canal installation.
The guard need not have a fixed eastern endpoint. -/
namespace Rule30.ForwardLoom.Bobbin.Guard
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal (Lower ground period column inverse field skew)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000

def anyHigh (p : Nat × Nat) : Nat → Bool
  | 0 => false
  | k+1 => p.1.testBit 0 || anyHigh (inverse p) k

def survey (p : Nat × Nat) : Nat → Bool
  | 0 => true
  | k+1 => anyHigh p 7 && survey (inverse p) k

theorem verified : survey (column 0) 533=true := by decide +kernel

theorem entry {m i : Nat} (g : survey (column i) m=true) (d : Nat) (l : d<m) :
    anyHigh (column (i+d)) 7=true := by
  induction m generalizing i d with
  | zero => omega
  | succ m ih =>
    rw [survey,Bool.and_eq_true] at g
    cases d with
    | zero => exact g.1
    | succ d =>
      rw [show i+(d+1)=i+1+d by omega]
      exact ih (i:=i+1) g.2 d (by omega)

theorem find {k i : Nat} (h : anyHigh (column i) k=true) :
    ∃ d,d<k ∧ ground 0 (i+d)=true := by
  induction k generalizing i with
  | zero => contradiction
  | succ k ih =>
    rw [anyHigh,Bool.or_eq_true] at h
    rcases h with a|a
    · exact ⟨0,by omega,a⟩
    obtain ⟨d,l,z⟩ := ih (i:=i+1) a
    exact ⟨d+1,by omega,by rw [show i+(d+1)=i+1+d by omega];exact z⟩

theorem initial (i : Nat) : ∃ d,d<7 ∧ ground 0 (i+d)=true := by
  have e := entry verified (i%533) (by omega)
  rw [Nat.zero_add] at e
  obtain ⟨d,l,g⟩ := find e
  refine ⟨d,l,?_⟩
  rw [←period 0 (i+d),←Nat.mod_add_mod,period]
  exact g

theorem seven (t i : Nat) : ∃ d,d<7 ∧ ground t (i+d)=true := by
  induction t generalizing i with
  | zero => exact initial _
  | succ t ih =>
    obtain ⟨d,l,e⟩ := ih (i+41)
    refine ⟨d,l,?_⟩
    rw [show i+41+d=i+d+41 by omega,ground,skew] at e
    exact e

theorem six : ∀ d : Fin 6,ground 0 (48+d.val)=false := by decide +kernel

def Silent (c : Clock) (j n δ : Nat) :=
  ∀ d : Nat,d<7 → picture c n δ (c.tap j+7-↑d)=false

theorem cutoff {c : Clock} {j n δ : Nat} {b : Int}
    (x : Lower c.x b 0) (o : Odd j n) (h : Silent c j n δ) :
    ↑j≤c.d-b+2*↑δ+5 := by
  have w := height c j
  by_cases g : c.tap j+7≤b-2*↑δ
  · let i := (b-(c.tap j+7+↑δ)).toNat
    obtain ⟨d,l,e⟩ := seven δ i
    have z := x.unreached δ (i+d) (by unfold i;omega)
    rw [e] at z
    have f := h d l
    rw [(exactRay c o δ).2 _ (by omega),frame,
      show c.tap j+7-↑d+↑δ=b-↑(i+d:Nat) by unfold i;omega,z] at f
    contradiction
  omega

end Rule30.ForwardLoom.Bobbin.Guard
