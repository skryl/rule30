import Rule30.CopperGuardStampBand

/-! A phase and position mark, valid even when the first low
occurs inside the eleven-tick sample. -/
namespace Rule30.Copper.GuardStamp
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000

variable {x : Row} {a i : Int} {t u : Nat}

private theorem offset : ∀k : Fin 11, 0<k.val → ∀d : Fin 3,
    ¬∀j : Fin 10, 2<d.val+j.val →
      bit (2+39*↑k.val-↑d.val-↑j.val)=glyph j.val := by decide +kernel

theorem off (h : Gate x a) (l : 0<t) (b : t≤10) (e : i≤a) :
    ¬Stamp (run x t) i := by
  have g := band h l b
  by_cases r : i<a-2
  · exact outside g r
  intro f
  apply offset ⟨t,by omega⟩ l ⟨(a-i).toNat,by omega⟩
  intro j z
  dsimp only at z ⊢
  rw [←f j,g _ (by omega)]
  exact same (by omega)

def Until (x : Row) (a : Int) (t : Nat) := ∀j, 11*j<t → ¬Low x a j

def visit (t : Nat) := (t+10)/11

def delay (t : Nat) := 11*visit t-t

theorem bound (t : Nat) : delay t≤10 ∧ t+delay t=11*visit t := by
  unfold delay visit;omega

theorem mark (h : Ready x a) (e : Until x a t) (b : u≤10) (w : i≤a) :
    Stamp (run x (t+u)) i ↔ i=a ∧ u=delay t := by
  let k := (t+u)/11
  let s := (t+u)%11
  have g := before (k:=k) h (fun j l => e j (by unfold k at l;omega))
  rw [show t+u=11*k+s by unfold k s;omega,run_add]
  by_cases z : s=0
  · rw [z,run,initial g.1 w]
    have r : u=delay t := by unfold s at z;unfold delay visit;omega
    simp [r]
  have l : ¬Stamp (run (run x (11*k)) s) i :=
    off g.1 (by omega) (by unfold s;omega) w
  have r : u≠delay t := by unfold s at z;unfold delay visit;omega
  simp [l,r]

end Rule30.Copper.GuardStamp
