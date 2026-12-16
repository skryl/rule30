import Rule30.QueueVetoRekeyPhase
import Rule30.PentaChorusSlot

/-! One public budget for all inputs through length k+1.
Only the residue modulo the selected ray's period enters the
choice between thirteen neighboring copies after the budget. -/
namespace Rule30.QueueVeto.Rekey
open Penta.Veil
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

def span (p : CTS.Program) (k : Nat) := 8^(k+(k+1+Penta.Chorus.width p*k))
def block (p : CTS.Program) (k r : Nat) := 2*span p k+period k*r
def choose (p : CTS.Program) (k r z : Nat) :=
  let a := block p k r+z
  a+period k*Penta.Chorus.align (3*k+2) a
def horizon (p : CTS.Program) (q : Panel) (k r : Nat) :=
  q.P*(block p k r+period k*13)+1

variable {p : CTS.Program} {w : Word} {q : Panel} {s k : Nat} {y : Row}

theorem scale (k : Nat) : period k=2^(3*k+2) := by
  rw [period,Nat.pow_add,Nat.pow_mul,Nat.mul_comm]

theorem aligned (p : CTS.Program) (k r z : Nat) :
    choose p k r z%13=0 := by
  rw [choose,scale k]
  exact (Penta.Chorus.aligns ..).2

theorem limits (p : CTS.Program) (k r z : Nat) (l : z<period k) :
    2*span p k≤choose p k r z ∧ choose p k r z<block p k r+period k*13 := by
  have g := (Penta.Chorus.aligns (3*k+2) (block p k r+z)).1
  have f := Nat.mul_le_mul_left (period k) (show Penta.Chorus.align (3*k+2) (block p k r+z)≤12 by omega)
  dsimp only [choose]
  constructor
  · unfold block;omega
  omega

theorem base_period (p : CTS.Program) (k r : Nat) : period k ∣ block p k r := by
  apply Nat.dvd_add _ (Nat.dvd_mul_right _ _)
  rw [span,show k+(k+1+Penta.Chorus.width p*k)=(k+1)+(k+Penta.Chorus.width p*k) by omega,
    Nat.pow_add,Nat.pow_succ]
  apply Nat.dvd_mul_left_of_dvd
  apply Nat.dvd_mul_right_of_dvd
  rw [period,Nat.mul_comm]
  exact Nat.mul_dvd_mul_left _ (by decide)

theorem chosen (p : CTS.Program) (k r z : Nat) (l : z<period k) :
    choose p k r z%period k=z := by
  obtain ⟨a,h⟩ := base_period p k r
  dsimp only [choose]
  rw [Nat.add_mul_mod_self_left,h,Nat.mul_add_mod,Nat.mod_eq_of_lt l]

def pick (p : CTS.Program) (q : Panel) (w : Word) (s k r : Nat) :=
  choose p k r (residue p q w s k)
def whenRaw (p : CTS.Program) (q : Panel) (w : Word) (s k r : Nat) :=
  q.P*pick p q w s k r+1

theorem rightPhase (p : CTS.Program) (q : Panel) (w : Word) (s k r : Nat) :
    pick p q w s k r%period k=residue p q w s k :=
  chosen _ _ _ _ (Nat.mod_lt _ (large k))

theorem suitable (p : CTS.Program) (q : Panel) (w : Word) (s k r : Nat) (h : 2∣q.P) :
    Penta.Chorus.Slot (horizon p q k r) (whenRaw p q w s k r) := by
  refine ⟨?_,?_⟩
  · have b : pick p q w s k r<block p k r+period k*13 :=
      (limits p k r (residue p q w s k) (Nat.mod_lt _ (large k))).2
    exact Nat.add_le_add_right (Nat.mul_le_mul_left q.P (Nat.le_of_lt b)) _
  obtain ⟨a,u⟩ := h
  have b : pick p q w s k r%13=0 := aligned ..
  obtain ⟨v,d⟩ := Nat.dvd_of_mod_eq_zero b
  rw [whenRaw,u,d,show 2*a*(13*v)=26*(a*v) by rw [show 26=2*13 by decide];ac_rfl]
  omega

theorem late (known : Loaded q w s) (kept : Past.Retains q (q.stream s) y k)
    (l : w.length≤k+1) (active : line p w k≠[]) (r : Nat) :
    readAt (opening p q y w.length k)<pick p q w s k r := by
  have g := dimensions known kept (Nat.le_refl k) (earlier_live p w k active)
  have e := Penta.Chorus.extent p w k
  have a : 8^(width (opening p q y w.length k))≤span p k := by
    apply Nat.pow_le_pow_right (by decide)
    rw [g.2.1]
    omega
  have b : 8^k≤span p k := Nat.pow_le_pow_right (by decide) (by omega)
  have f := g.2.2.2
  have d : 2*span p k≤pick p q w s k r :=
    (limits p k r (residue p q w s k) (Nat.mod_lt _ (large k))).1
  rw [readAt,g.1]
  omega

end Rule30.QueueVeto.Rekey
