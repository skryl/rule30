import Rule30.QuickStopCadenceDuetResult
import Rule30.CompassQueueFlareMillSocketRead

/-! Two literal sites on the pure phase-38 Flare background. Every station uses the same fixed site-2 detector and the same table (0, 01) as Cadence Duet. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

def lap (n : Nat) := 286*n
def rail (n : Nat) : Int := 597+↑(lap n)
def board (n : Nat) (a b : Bool) : Row := Mill.Socket.load bare (n+2) false a (!b)
def stop (n : Nat) := 1194+572*n
def due (n : Nat) := 1194+858*n

def west : Period where
  bits := List.ofFn fun i : Fin 143 => bit (62-↑i.val)
  positive := by rw [List.length_ofFn];decide

def east : Period where
  bits := List.ofFn fun i : Fin 143 => bit (65+↑i.val)
  positive := by rw [List.length_ofFn];decide

def code (n : Nat) : Encoding where
  left := west
  right := east
  start _ := rail n
  data w := [w[1]?.getD true,!(w[0]?.getD false)]

theorem literal (n : Nat) (a b : Bool) (j : Int) :
    board n a b j=(if j=rail n+1 then !a else if j=rail n then b else bare j) := by
  rw [board,Mill.Socket.load,Bool.not_not,
    show Mill.Socket.lhs (n+2) false=rail n+1 by
      unfold Mill.Socket.lhs Mill.Socket.off Mill.base rail lap;simp;omega,
    show Mill.Socket.rhs (n+2)=rail n by unfold Mill.Socket.rhs Mill.base rail lap;omega]

theorem encoded (n : Nat) (a b : Bool) : (code n).row [a,b]=board n a b := by
  funext j
  rw [literal,Encoding.row]
  have z : rail n=597+286*↑n := by unfold rail lap;omega
  dsimp only [code]
  split
  · simp only [west,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,
      if_neg (show j≠rail n+1 by omega),if_neg (show j≠rail n by omega),bare]
    exact same (by omega)
  split
  · rename_i l
    rw [List.length_cons,List.length_cons,List.length_nil] at l
    rcases (show j=rail n ∨ j=rail n+1 by omega) with rfl|rfl
    · simp [show rail n≠rail n+1 by omega]
    simp [show (rail n+1-rail n).toNat=1 by omega]
  rename_i l
  rw [List.length_cons,List.length_cons,List.length_nil] at l
  simp only [east,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,
    if_neg (show j≠rail n+1 by omega),if_neg (show j≠rail n by omega),bare,
    List.length_cons,List.length_nil]
  exact same (by omega)

theorem clean (n : Nat) : board n false true=bare :=
  (Mill.Socket.ready (n+2)).opened.unchanged false

theorem periodic (n : Nat) : run bare (lap n)=bare := by
  rw [show lap n=11*(26*n) by unfold lap;omega,Mill.Socket.returns]

theorem address (n : Nat) (a b : Bool) :
    board n (!a) b=Copy.flip (board n a b) (rail n+1) ∧
    board n a (!b)=Copy.flip (board n a b) (rail n) := by
  constructor <;> funext j <;> by_cases p : j=rail n <;> by_cases q : j=rail n+1 <;>
    simp_all [Copy.flip,literal] <;> omega

theorem outcome (n : Nat) (a b : Bool) :
    (Halts CTS.next CTS.halted (Duet.start a b) → Hit (trace (board n a b) 2) (stop n)) ∧
    (¬Halts CTS.next CTS.halted (Duet.start a b) → Quiet (trace (board n a b) 2)) := by
  have v := Mill.Socket.delayed (n+2) 0 false a (!b) false
  dsimp only at v
  rw [Mill.Socket.plain,Nat.mul_zero,Nat.zero_add,
    show Mill.Socket.deadline (n+2)=stop n by unfold Mill.Socket.deadline stop;omega] at v
  rw [Duet.halts]
  exact ⟨fun h => v.1 (by cases a <;> cases b <;> simp_all [Mill.Socket.output,Mill.Socket.test]),
    fun h => v.2 (by cases a <;> cases b <;> simp_all [Mill.Socket.output,Mill.Socket.test])⟩

theorem autonomous (n : Nat) (a b : Bool) :
    (∃ t,double (trace (board n a b) 2) t) ↔ Halts CTS.next CTS.halted (Duet.start a b) := by
  constructor
  · rintro ⟨t,p⟩
    exact Classical.byContradiction (fun h => ((outcome n a b).2 h).absent t p)
  intro h
  exact ⟨_,((outcome n a b).1 h).first.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift
