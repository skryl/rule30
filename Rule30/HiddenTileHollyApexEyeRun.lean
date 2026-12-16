import Rule30.HiddenTileHollyApexEye
import Rule30.HiddenTileHollySixteenPeriod
import Rule30.TagRelayApexBeaconPrefix

/-! The open receiver is stationary on a single Rule 30 trajectory.
Its western half-line is independent of the evolving eastern data
and has an ultimately periodic extension. -/
namespace Rule30.TagRelay.Apex.Eye
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code place placed repeating limit)
open Routing.Op (LeftEq)
open Fir (view)

def layers : Nat → Row
  | 0 => fun _ => false
  | k+1 => issue (layers k)
def control : Row := fun j => if j<0 then layers ((-j).toNat/period+1) j else false
def install (east : Row) : Row := fun j =>
  if j<0 then control j else if j<29 then (code 5).testBit j.toNat else east (j-29)
def Armed (x : Row) (b : Bool) := Ready x control (phase b)
def observed (x : Row) (k : Nat) := sample (run x (period*k))
def state (x : Row) : Nat → Bool
  | 0 => false
  | k+1 => observed x k

variable {x : Row} {b : Bool} {k t : Nat}

theorem stabilized (n m : Nat) (j : Int) (l : j<0)
    (a : -j≤12337*↑n) (d : -j≤12337*↑m) : layers n j=layers m j := by
  induction n generalizing m j with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [layers,layers]
      apply same l
      intro u p q
      exact ih _ _ q (by omega) (by omega)

theorem installed : LeftEq control (issue control) := by
  intro j l
  rw [control,if_pos l,layers]
  apply same l
  intro u p q
  rw [control,if_pos q]
  exact stabilized _ _ _ q (by unfold period;omega) (by unfold period;omega)

theorem initial (east : Row) : Armed (install east) false := by
  constructor
  · intro j l
    rw [install,if_pos l]
  intro k l
  change k<29 at l
  rw [install,if_neg (by omega),if_pos (by omega),Int.zero_add]
  rfl

theorem openEast (east : Row) (j : Int) (l : 0≤j) : install east (29+j)=east j := by
  rw [install,if_neg (by omega),if_neg (by omega),show (29:Int)+j-29=j by omega]

theorem Armed.ready (g : Armed x b) : Ready x (issue control) (phase b) :=
  ⟨g.base.trans installed,g.word⟩

theorem Armed.next (g : Armed x b) : Armed (run x period) (sample x) := returned g.ready

theorem Armed.set (g : Armed x true) : sample x=true := (docked g.ready).latched

theorem western : ∃a p,0<p ∧ a+p≤limit period period ∧ Birch.Exterior control a p := by
  have z : Armed (place control 5) false := placed _ _
  apply repeating (i:=5) (by decide) (by unfold period;omega)
  intro j l
  rw [view,Int.sub_self,Int.zero_add]
  exact z.next.base j l

theorem visit (g : Armed x false) (k : Nat) :
    Armed (run x (period*k)) (state x k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [Nat.mul_succ,run_add,state]
    exact ih.next

theorem actual (x : Row) (k : Nat) :
    observed x k=logic (run x (period*k+12112) 116) (run x (period*k+12112) 117)
      (run x (period*k+12112) 118) := by rw [run_add];rfl

theorem holds (g : Armed x false) (k : Nat) :
    state x k=true ↔ ∃j,j<k ∧ observed x j=true := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    rw [state]
    constructor
    · intro z;exact ⟨k,by omega,z⟩
    rintro ⟨j,l,h⟩
    by_cases a : j=k
    · subst j;exact h
    have z := visit g k
    rw [ih.mpr ⟨j,by omega,h⟩] at z
    exact z.set

theorem Armed.hears (g : Armed x b) (l : t≤11116) :
    run x t sensor=Fixed.tone (phase b) t :=
  Beacon.hears (r:=plate) (n:=995) (y:=control) g.ready (by decide) l

theorem heartbeat (g : Armed x false) (k : Nat) :
    run x (period*k+2115) sensor=(!(state x k)) := by
  rw [run_add,(visit g k).hears (by decide)]
  cases state x k <;> decide +kernel

end Rule30.TagRelay.Apex.Eye
