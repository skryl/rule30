import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchClear
import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchRaise

/-!
The old register value reaches the contact. Two cells of the running
eastern word join it in a nonlinear gate. There is no command choice
at this gate. The rail carries the result into the next operation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch
open Bands
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 32000000

def waiting (x : Bool) := if x then lit6 else dim6
def target (y : Bool) := if y then raised else clear
def action (x a b : Bool) := !x && (a || b)
def decision (w : Nat) := action (w.testBit 0) (w.testBit 8) (w.testBit 11)

def check (x : Bool) (i : Nat) :=
  (waiting x).all fun s =>
    !s.mask.testBit i ||
      ((s.low.testBit 0 == x) && (target (action x (i.testBit 0) (i.testBit 3))).any
        (fun r => s.low == r.low && r.mask.testBit i))

theorem partition : ∀x : Bool,∀i : Fin 512,check x i.val=true := by decide +kernel

variable {x : Bool} {w : Nat}

theorem prepare (h : (state x).Holds w) : Live (waiting x) (compute front w) := by
  cases x
  · exact dimRun (Bands.singleton.mpr h)
  · exact litRun (Bands.singleton.mpr h)

theorem split (h : Live (waiting x) w) :
    w.testBit 0=x ∧ Live (target (decision w)) w := by
  obtain ⟨s,hs,h⟩ := h
  let i := (w>>>8)%512
  have hi := partition x ⟨i,Nat.mod_lt _ (by decide)⟩
  have e := List.all_eq_true.mp hi s hs
  have a : s.mask.testBit i=true := h.2
  change (!s.mask.testBit i ||
      ((s.low.testBit 0 == x) && (target (action x (i.testBit 0) (i.testBit 3))).any
        (fun r => s.low == r.low && r.mask.testBit i)))=true at e
  rw [a,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at e
  have t := (Band.lowBit h 0 (by decide)).trans e.1
  have p (j : Nat) (l : j<9) : i.testBit j=w.testBit (8+j) := by
    unfold i
    rw [show 512=2^9 by rfl,Nat.testBit_mod_two_pow,decide_eq_true l,
      Bool.true_and,Nat.testBit_shiftRight]
  obtain ⟨r,l,b⟩ := List.any_eq_true.mp e.2
  rw [Bool.and_eq_true,beq_iff_eq] at b
  rw [p 0 (by decide),p 3 (by decide)] at l
  rw [decision,t]
  exact ⟨rfl,⟨r,l,h.1.trans b.1,b.2⟩⟩

theorem relay (h : Live (target x) w) : (state x).Holds (compute back w) := by
  cases x
  · exact Bands.singleton.mp (darkRun h)
  · exact Bands.singleton.mp (brightRun h)

theorem witness (h : Live (target x) w) :
    (round w).testBit 5=x := by
  cases x
  · obtain ⟨s,hs,h⟩ := Bands.advance darkCheck2 (Bands.advance darkCheck1 h)
    change s.Holds (round w) at h
    rw [Band.lowBit h _ (by decide)]
    simp only [dark2,List.mem_singleton] at hs
    subst s
    decide +kernel
  obtain ⟨s,hs,h⟩ := Bands.advance brightCheck2 (Bands.advance brightCheck1 h)
  change s.Holds (round w) at h
  rw [Band.lowBit h _ (by decide)]
  simp [bright2] at hs
  rcases hs with rfl|rfl|rfl <;> decide +kernel

def sample (w : Nat) := compute front w
def run (w : Nat) := compute back (sample w)

theorem gate (h : (state x).Holds w) :
    (sample w).testBit 0=x ∧
    (round (sample w)).testBit 5=decision (sample w) ∧
    (state (decision (sample w))).Holds (run w) := by
  obtain ⟨e,f⟩ := split (prepare h)
  exact ⟨e,witness f,relay f⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch
