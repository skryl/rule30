import Rule30.QuickStopBeatResult

/-! Recover the phase from earlier samples at the stationary
clock. In the eight three-digit calibrations at command two,
only the reserved result both arrives in phase and gives the
literal 100 on the three moving sites. -/
namespace Rule30.Quick.Stop.Free.Port.Beat
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Mode
open Ruler (frame)

def phaseTest (x : Row) (t : Nat) :=
  11≤t ∧ ∀ i<4,run x (t-11+i) 3=idle i

theorem phase {x : Row} {t : Nat} (l : 11≤t) (e : ∀ u<t,run x u 3=idle u) :
    phaseTest x t ↔ t%11=0 := by
  constructor
  · rintro ⟨_,h⟩
    have g : ∀ i : Fin 11,(∀ j : Fin 4,idle (i.val+j.val)=idle j.val) → i.val=0 := by
      decide +kernel
    apply g ⟨t%11,by omega⟩
    intro j
    have r := j.isLt
    have u := h j.val r
    rw [e _ (by omega),idle,show (t-11+j.val)%11=(t%11+j.val)%11 by omega] at u
    exact u
  intro g
  refine ⟨l,fun i v => ?_⟩
  rw [e _ (by omega),idle,idle,show (t-11+i)%11=i%11 by omega]

theorem activePhase (t : Nat) (l : 11≤t) (h : t≤923) :
    phaseTest (start active) t ↔ t%11=0 := by
  have g := (ready active).break_at accepted.1
  rw [accepted.2] at g
  exact phase l (fun u v => g.1 u (by omega))

theorem reportsInPhase :
    phaseTest (start active) 22 ∧ phaseTest (start active) 154 ∧
    phaseTest (start active) 880 ∧ phaseTest (start active) 891 ∧
    phaseTest (start loop) 22 := by
  refine ⟨?_,?_,?_,?_,(phase (by decide) (fun u _ => negative loop (by decide) u)).mpr (by decide)⟩
  all_goals exact (activePhase _ (by decide) (by decide)).mpr (by decide)

def calibration (a b c : Bool) := 67+8*a.toNat+16*b.toNat+32*c.toNat
def field (x : Row) := x 70 && !x 66 && !x 65

set_option maxRecDepth 5000
set_option maxHeartbeats 7000000

private theorem wordAt (n : Nat) :
    field ((clock active).row n)=
      let z := Watched.Control.Motion.Vault.Ray.walk (word active) (4+2*n)
      z.testBit 29 && !z.testBit 25 && !z.testBit 24 := by
  rw [actual,field]
  have u := (upper active).run (4+2*n)
  rw [show (70:Int)=41+↑(29:Nat) from rfl,show (66:Int)=41+↑(25:Nat) from rfl,
      show (65:Int)=41+↑(24:Nat) from rfl,u,u,u]

theorem selected (a b c : Bool) :
    let n := calibration a b c
    let r := clock active
    let t := 4+2*n
    (∀ j v,Binary.parse r 4 (frame (start active) t) j v=true ↔ 2=j ∧ v=[a,b,c]) ∧
    (phaseTest (start active) t ↔ [a,b,c]=[true,false,false]) ∧
    (field (frame (start active) t)=true ↔ [a,b,c]=[true,false,false]) := by
  have e : (clock active).E+calibration a b c=Binary.age 2 [a,b,c] := by
    cases a <;> cases b <;> cases c <;> decide
  have l : [a,b,c].length≤Binary.capacity (clock active) 4 2 := by
    change 3≤(clock active).E.log2+6
    omega
  have v : 11≤4+2*calibration a b c ∧ 4+2*calibration a b c≤923 := by
    cases a <;> cases b <;> cases c <;> decide
  dsimp only
  rw [activePhase _ v.1 v.2,←actual,wordAt]
  refine ⟨Binary.parsed _ e l,?_⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

end Rule30.Quick.Stop.Free.Port.Beat
