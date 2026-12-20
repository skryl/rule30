import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotor

/-!
A one-cell diagnostic at the command or either fresh arithmetic output.
The next epoch and every later epoch retain the resulting state. All
three interventions leave the independently generated deadline intact.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor
open LampStop.Octave.Half.Band
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open Ruler (frame)
set_option maxRecDepth 3600
set_option maxHeartbeats 2600000

inductive Pin
  | command
  | units
  | high
  deriving DecidableEq, Repr

def Pin.age : Pin → Nat
  | .command => 0
  | .units => 16
  | .high => 17

def Pin.slot : Pin → Nat
  | .command => 4
  | .units => 1
  | .high => 0

def Pin.value (r : Reg) : Pin → Bool
  | .command => r.g
  | .units => r.next.q
  | .high => r.next.z

def Pin.revise (r : Reg) : Pin → Reg
  | .command => {r with g := !r.g}
  | .units => {r with z := !r.z, q := !r.q}
  | .high => {r with z := !r.z}

def Pin.edit (p : Pin) (x : Row) (j : Int) (r : Reg) :=
  put (frame x p.age) (j-18+↑p.slot) (!p.value r)

def Pin.after (r : Reg) : Pin → Reg
  | .command => ({r with g := !r.g} : Reg).next
  | .units => {r.next with q := !r.next.q, z := r.next.z ^^ !r.g}
  | .high => {r.next with z := !r.next.z}

theorem Pin.altered (p : Pin) (r : Reg) :
    (p.revise r).next=p.after r ∧ p.after r≠r.next := by
  rcases r with ⟨_|_,_|_,_|_⟩ <;> cases p <;> decide

theorem Pin.change (p : Pin) (r : Reg) :
    ∀i : Fin 18, ((p.revise r).layer true false p.age).testBit i.val=
      if i.val=p.slot then !p.value r else (r.layer true false p.age).testBit i.val := by
  rcases r with ⟨_|_,_|_,_|_⟩ <;> cases p <;> decide +kernel

def replace (x : Row) (j : Int) (r : Reg) : Row :=
  fun i => if i<j then r.seed.testBit (i-(j-18)).toNat else x i

variable {x y : Row} {j : Int} {k : Nat} {c : Bool} {r : Reg}

theorem Live.congr (h : Live x j k c r) (e : ∀i,j-18≤i → y i=x i) :
    Live y j k c r := by
  refine ⟨h.1.congr (fun i l => e i (by omega)),?_⟩
  intro i l
  rw [e _ (by omega)]
  exact h.2 i l

theorem Port.replace (h : Port x j k c) (s : Reg) :
    Live (Rotor.replace x j s) j k c s := by
  constructor
  · apply h.congr
    intro i l
    rw [Rotor.replace,if_neg (by omega)]
  intro i l
  rw [Rotor.replace,if_pos (by omega),show (j-18+↑i-(j-18)).toNat=i by omega]

theorem Live.sample (h : Live x j (k+1) c r) (p : Pin) :
    frame x p.age (j-18+↑p.slot)=p.value r := by
  have a := h.report
  rw [decide_eq_true (show 0<k+1 by omega),Reg.during,if_pos rfl] at a
  cases p with
  | command =>
    rw [Pin.age,Ruler.origin,show j-18+↑Pin.command.slot=j-14 by rw [Pin.slot];omega]
    exact h.read.2.2
  | units =>
    rw [show j-18+↑Pin.units.slot=j-17 by rw [Pin.slot];omega]
    exact a.1
  | high =>
    rw [show j-18+↑Pin.high.slot=j-18 by rw [Pin.slot];omega]
    exact a.2

theorem Live.edit (h : Live x j (k+1) c r) (p : Pin) :
    Live (frame (p.edit x j r) (272-p.age)) j k c (p.after r) := by
  have a : p.age≤272 := by cases p <;> decide
  have b : p.slot<18 := by cases p <;> decide
  have alt := h.1.replace (p.revise r)
  have e : ∀i,j-18≤i → p.edit x j r i=frame (replace x j (p.revise r)) p.age i := by
    intro i l
    by_cases m : j≤i
    · rw [Pin.edit,put,if_neg (by omega)]
      apply Ruler.same (a:=j) _ _ _ m
      intro v g
      rw [replace,if_neg (by omega)]
    have z : i=j-18+↑(i-(j-18)).toNat := by omega
    generalize f : (i-(j-18)).toNat=n at z
    have f0 : n<18 := by omega
    have active {y : Row} {s : Reg} (g : Live y j (k+1) c s) :
        frame y p.age i=(s.layer true false p.age).testBit n := by
      have w : Strip (frame y p.age) (j-18) 18 (s.layer true false p.age) :=
        fly g.2 s.bound (fun t l => g.1.1 t (by omega))
      rw [z]
      exact w n f0
    rw [Pin.edit,put,active h,active alt,p.change r ⟨n,f0⟩]
    simp only [show (i=j-18+↑p.slot)↔n=p.slot by omega]
  rw [←(p.altered r).1]
  apply alt.step.congr
  intro i l
  rw [Ruler.same e _ _ l,←Ruler.add,Nat.add_sub_of_le a]

theorem Live.future (h : Live x j (k+1) c r) (p : Pin) (m : Nat) (l : m≤k) :
    Live (frame (p.edit x j r) (272-p.age+272*m)) j (k-m) c ((p.after r).roll m) := by
  rw [Ruler.add]
  exact (h.edit p).repeat m l

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor
