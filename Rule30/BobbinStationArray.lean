import Rule30.BobbinStationTransport
import Rule30.BobbinStationStored

/-!
A finite instruction prefix with a fixed terminal read. After erase,
the entire western half-line alternates. This excludes even reports
that could overlap the control boundary and gives fixed backgrounds
for programs of every length.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank
open Flight (Blank span site)
open HiddenTile.Restart (Past)
open Motion (Tape)
open Stream (wire)
open Home (Band)
set_option Elab.async false
set_option maxHeartbeats 1400000

def stripe : Tape := fun i => decide (i%2=0)
def stop := controller .erase stripe
def program (s : List Op) := wire s stop

private theorem align : ∀ a b c d e f r : Bool,
    localRule a b c=(!r) → localRule b c d=r →
    localRule c d e=(!r) → localRule d e f=r → a=r := by decide +kernel

variable {x : Row} {v : Tape} {p : Bool} {s : List Op} {j : Int}

theorem pull (h : Past (Rule30.step x) j) : Past x (j-4) := by
  intro i hi
  have a := h (i+1) (by omega)
  have b := h (i+2) (by omega)
  have c := h (i+3) (by omega)
  have d := h (i+4) (by omega)
  rw [Rule30.step,show i+1-1=i by omega,show i+1+1=i+2 by omega] at a
  rw [Rule30.step,show i+2-1=i+1 by omega,show i+2+1=i+3 by omega] at b
  rw [Rule30.step,show i+3-1=i+2 by omega,show i+3+1=i+4 by omega] at c
  rw [Rule30.step,show i+4-1=i+3 by omega,show i+4+1=i+5 by omega] at d
  apply align _ (x (i+1)) (x (i+2)) (x (i+3)) (x (i+4)) (x (i+5))
  · rw [a]
    by_cases l : i%2=0
    · rw [decide_eq_true l,decide_eq_false (by omega)];rfl
    rw [decide_eq_false l,decide_eq_true (by omega)];rfl
  · rw [b,show (i+2)%2=i%2 by omega]
  · rw [c]
    by_cases l : i%2=0
    · rw [decide_eq_true l,decide_eq_false (by omega)];rfl
    rw [decide_eq_false l,decide_eq_true (by omega)];rfl
  rw [d,show (i+4)%2=i%2 by omega]

theorem reverse (t : Nat) (h : Past (run x t) j) : Past x (j-4*↑t) := by
  induction t generalizing j with
  | zero => simpa using h
  | succ t ih =>
    rw [run] at h
    rw [show j-4*↑(t+1:Nat)=j-4-4*↑t by omega]
    exact ih (pull h)

theorem stripeBand (h : Input x stripe p) : Band x 0 := by
  intro i hi
  have e := h.left (-i).toNat
  rw [show (0:Int)-↑(-i).toNat=i by omega,stripe] at e
  rw [e]
  simp
  omega

theorem background (h : Input x (program s) p) : Past x (-4*↑(s.length*272+272)) := by
  obtain ⟨_,g⟩ := Stream.passage h
  have z := stripeBand (show Input _ stripe _ from g.round)
  rw [←run_add] at z
  rw [show (-4:Int)*↑(s.length*272+272)=0-4*↑(s.length*272+272) by omega]
  exact reverse _ (fun i hi => z _ (by omega))

private theorem noMarker (h : Input x stripe p) (t : Nat) : ¬Compact.Phase (run x t) := by
  intro z
  have a : run x t 0=false := z 0 (by decide)
  rw [(stripeBand h).persists (by decide) t 0 (by decide)] at a
  contradiction

theorem gap {o r : Op} (h : Input x (controller o (controller r v)) p)
    {t : Nat} (lo : 0<t) (hi : t<272) : ¬Pair.detector.fires (run x t) := by
  intro z
  have a := guarantees (op:=Op.erase) (p:=false) z
  rw [←run_add] at a
  by_cases b : t+8<272
  · have := (h.phase _ b).mp a
    omega
  have c := h.round.phase (t+8-272) (by omega)
  rw [←run_add,show 272+(t+8-272)=t+8 by omega] at c
  have := c.mp a
  omega

private theorem last (h : Input x stop p) (t : Nat) :
    Pair.detector.fires (run x t) ↔ t=0 ∧ x 6=true := by
  change Input x (controller .erase stripe) p at h
  by_cases z : t=0
  · subst t;rw [run,Pair.detector,h.watch,h.data];simp
  refine iff_of_false ?_ (by simp [z])
  intro f
  have a := guarantees (op:=Op.erase) (p:=false) f
  rw [←run_add] at a
  by_cases b : t+8<272
  · have := (h.phase _ b).mp a
    omega
  rw [show t+8=272+(t+8-272) by omega,run_add] at a
  exact noMarker h.round _ a

theorem alarm (h : Input x (program s) p) (ok : Op.erase∉s) (t : Nat) :
    Pair.detector.fires (run x t) ↔ t=s.length*272 ∧ run x (s.length*272) 6=true := by
  induction s generalizing x p t with
  | nil => exact last h t
  | cons o s ih =>
    have e : o≠Op.erase := by intro z;subst o;exact ok (by simp)
    have f : Op.erase∉s := fun a => ok (List.mem_cons_of_mem o a)
    change Input x (controller o (program s)) p at h
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ 272]
    by_cases b : t<272
    · refine iff_of_false ?_ (by omega)
      by_cases z : t=0
      · subst t
        change ¬ (watch .erase false).fires x
        rw [h.watch];simp [e]
      cases s with
      | nil => exact gap (r:=.erase) h (by omega) b
      | cons r s => exact gap (r:=r) h (by omega) b
    rw [show t=272+(t-272) by omega,run_add,run_add,ih h.round f]
    exact and_congr (by omega) Iff.rfl

end Rule30.Quad.Command.BobbinStation.Bank
