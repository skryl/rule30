import Rule30.CyclicScanHornRepairSimulation
import Rule30.HiddenTileHollyNinePeriod

/-! One common ultimately periodic installation at fixed p handles both unedited inputs. All diagnostics use this same installation and no additional control bits. -/
namespace Rule30.CyclicScan.HornRepair
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine hiding yes blank
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key Mode Edit Test
set_option Elab.async false

def endAt (p : Nat) := firstPop p+8

theorem repeatsKey (p k : Nat) (l : endAt p≤k) :
    key p (k+8)=key p k := by
  unfold endAt at l
  unfold key
  repeat' first | rfl | omega | split

theorem repeats (p : Nat) : Repeats (script p) (7*endAt p) 56 := by
  refine ⟨by decide,fun i l => ?_⟩
  rw [script,script,show (i+56)/7=i/7+8 by omega,show (i+56)%7=i%7 by omega,
    show i/7+8+1=i/7+1+8 by omega,repeatsKey _ _ (by omega),repeatsKey _ _ (by omega)]

def choose (w : List Bool) := initialPhase (decide (w.length%2=1))

def select (e : Encoding) : Encoding where
  left := e.left
  right := e.right
  start w := e.start (List.replicate (choose w).val false)
  data w := e.data (List.replicate (choose w).val false)

theorem common (p : Nat) : ∃e : Encoding,∀b,Ready (e.row (input p b)) p b := by
  obtain ⟨a,d,l,_,h⟩ := recurring (repeats p)
  refine ⟨select (install (script p) a d l),fun b => ?_⟩
  have g := h (List.replicate (choose (input p b)).val false)
  have z : choose (input p b)=initialPhase b := by
    rw [choose,input,List.length_cons,List.length_replicate]
    cases b
    · rw [decide_eq_false (by simp <;> omega)]
    rw [decide_eq_true (by simp <;> omega)]
  rw [reads] at g
  conv at g => rhs;rw [z]
  exact g

theorem physical (p : Nat) : ∃e : Encoding,∀b,
    let x := e.row (input p b)
    Ready x p b ∧ simulation.Rel (initialState p b) x ∧
    (Halts CTS.next original.marked (initialState p b) ↔ detector.eventually x) ∧
    (b=true → ∀n,Again x p (clean true) (tailAt p n)) ∧
    (b=true → ∀a t, detector.fires (picture x p (patch a) t) ↔
       detector.fires (run x t) ∧ t≠dateAt (atPop p a) ∧
        (a=nick → t≠dateAt (firstPop p+9))) := by
  obtain ⟨e,h⟩ := common p
  refine ⟨e,fun b => ⟨h b,starts (h b),(h b).correct,?_,?_⟩⟩
  · rintro rfl;exact reissued (h true)
  rintro rfl;exact alarmsAfter (h true)

end Rule30.CyclicScan.HornRepair
