import Rule30.DoubleTapeThreeSignal
import Rule30.DoubleTapeThreeDelimiter

/-!
Selected reporting boundaries for arbitrary stationary commands.
Every trit remains available on the silent boundaries, including 0.
Both choices consume exactly the same number of ticks and cells.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Report
open Ruler
set_option Elab.async false

abbrev Flags := Nat → Bool
def side (b : Bool) : Key := if b then 0 else 1
def slots (m : Nat) := 3*m+5
def wait (m : Nat) := 404*(3*m+4)
def fits (m : Nat) (p : Cycle.Stream) := ∀ i, 1211+(p i).period≤1212*m
def wrap (m : Nat) (p : Cycle.Stream) (r : Flags) : Cycle.Stream := fun i =>
  let j := i%slots m
  let k := i/slots m
  if j≤3*m then .key (Safe.word j)
  else if j=3*m+4 then p k
  else if j=3*m+2 then .key 1 else .key (side (r k))
def period (m : Nat) (p : Cycle.Stream) (i : Nat) := wait m+(p i).period
def input (m : Nat) (p : Cycle.Stream) (r : Flags) (q : State) := Cycle.input (wrap m p r) q
def Site (m : Nat) (p : Cycle.Stream) (r : Flags) (i : Nat) (x : Row) (q : State) :=
  Cycle.Ready (wrap m p r) (slots m*i) x q
def clock (m : Nat) (p : Cycle.Stream) : Nat → Nat
  | 0 => 0
  | i+1 => clock m p i + period m p i

variable {m n i j t : Nat} {p : Cycle.Stream} {r : Flags} {x y : Row} {q : State}

theorem key (m : Nat) (p : Cycle.Stream) (r : Flags) (i j : Nat) (le : j≤3*m) :
    wrap m p r (slots m*i+j)=.key (Safe.word j) := by
  have lt : j<slots m := by unfold slots;omega
  simp only [wrap,Nat.mul_add_mod,Nat.mod_eq_of_lt lt,if_pos le]

private theorem suffix (m : Nat) (p : Cycle.Stream) (r : Flags) (i j : Nat)
    (a : 3*m<j) (b : j<slots m) :
    wrap m p r (slots m*i+j)=
      if j=3*m+4 then p i else if j=3*m+2 then .key 1 else .key (side (r i)) := by
  have pos : 0<slots m := by unfold slots;omega
  simp only [wrap,Nat.mul_add_mod,Nat.mod_eq_of_lt b,if_neg (Nat.not_le_of_lt a),
    Nat.mul_add_div pos,Nat.div_eq_of_lt b,Nat.add_zero]

theorem flank (m : Nat) (p : Cycle.Stream) (r : Flags) (i j : Nat) (e : j=1 ∨ j=3) :
    wrap m p r (slots m*i+(3*m+j))=.key (side (r i)) := by
  rw [suffix _ _ _ _ _ (by omega) (by unfold slots;omega),
    if_neg (by omega),if_neg (by omega)]

theorem pivot (m : Nat) (p : Cycle.Stream) (r : Flags) (i : Nat) :
    wrap m p r (slots m*i+(3*m+2))=.key 1 := by
  rw [suffix _ _ _ _ _ (by omega) (by unfold slots;omega),if_neg (by omega),if_pos rfl]

theorem payload (m : Nat) (p : Cycle.Stream) (r : Flags) (i : Nat) :
    wrap m p r (slots m*i+(3*m+4))=p i := by
  rw [suffix _ _ _ _ _ (by omega) (by unfold slots;omega),if_pos rfl]

theorem Site.here (h : Site m p r i x q) : Safe.Here (3*m) x q :=
  Safe.ofReady h (key m p r i)

theorem Site.long (h : Site m p r i x q) (e : r i=true) : Safe.Here (3*m+1) x q := by
  apply Safe.ofReady h
  intro j le
  by_cases v : j≤3*m
  · exact key _ _ _ _ _ v
  rw [show j=3*m+1 by omega,flank _ _ _ _ _ (Or.inl rfl),e]
  simp [Safe.word,side]

private theorem head_state (m : Nat) (q : State) :
    Three.state Safe.word q (3*m+1)=Three.next 1 q := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 3*(m+1)+1=3*m+1+1+1+1 by omega,Three.state,Three.state,Three.state,ih]
    simp only [Safe.word,Nat.succ_ne_zero,if_false]
    exact (show ∀ a : State, Three.next 0 (Three.next 0 (Three.next 0 a))=a
      by decide +kernel) _

theorem Site.head (h : Site m p r i x q) :
    Cycle.Ready (wrap m p r) (slots m*i+(3*m+1))
      (run x (404*(3*m+1))) (Three.next 1 q) := by
  have a (j : Nat) (le : j≤3*m+1) :
      Cycle.Ready (wrap m p r) (slots m*i+j) (run x (404*j)) (Three.state Safe.word q j) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      have b := (ih (by omega)).step.2
      rw [key _ _ _ _ _ (by omega),Op.period,Op.next] at b
      rw [Nat.mul_succ,run_add,←Nat.add_assoc,Three.state]
      exact b
  rw [←head_state m]
  exact a _ (by omega)

theorem Site.leave (h : Site m p r i x q) :
    Cycle.Ready (wrap m p r) (slots m*i+(3*m+4)) (run x (wait m)) q := by
  have a := h.head.step.2
  rw [flank _ _ _ _ _ (Or.inl rfl),Op.period,Op.next,←run_add,←Nat.mul_succ,
    Nat.add_assoc] at a
  have b := a.step.2
  rw [pivot,Op.period,Op.next,←run_add,←Nat.mul_succ,Nat.add_assoc] at b
  have c := b.step.2
  have identity (v : Bool) (s : State) :
      Three.next (side v) (Three.next 1 (Three.next (side v) (Three.next 1 s)))=s :=
    by decide +revert +kernel
  rw [flank _ _ _ _ _ (Or.inr rfl),Op.period,Op.next,←run_add,←Nat.mul_succ,
    Nat.add_assoc,identity] at c
  exact c

theorem Site.step (h : Site m p r i x q) :
    (p i).Trace (run x (wait m)) q ∧
    Site m p r (i+1) (run x (period m p i)) ((p i).next q) := by
  have a := h.leave.step
  rw [payload,←run_add] at a
  rw [Site,Nat.mul_succ,show slots m*i+slots m=slots m*i+(3*m+4)+1 by unfold slots;omega]
  exact a

theorem gap (h : Safe.Here n x q) (d : Drive (run x t) 1) (lt : t≤404*n) : t=0 := by
  obtain ⟨y,a,e⟩ := h.complete
  have v : Drive (run y t) 1 := by
    intro j lo hi
    have z := Ruler.same e t (j-↑t) (by unfold Safe.size;omega)
    rw [frame,frame,Int.sub_add_cancel] at z
    exact z.symm.trans (d j lo hi)
  obtain ⟨k,rfl,b⟩ := a.clock.mp v
  by_cases z : k=0
  · simp [z]
  simp [Safe.word,z] at b

theorem Site.mark (h : Site m p r i x q) :
    (Safe.alarm (3*m+1)).fires x ↔ r i=true ∧ q=0 := by
  rw [Safe.hit]
  constructor
  · intro a
    refine ⟨?_,h.2.unique a.2.now⟩
    obtain ⟨y,b,c⟩ := a.complete
    have d := h.head.step.1
    rw [flank _ _ _ _ _ (Or.inl rfl),Op.Trace] at d
    have k := (b.advance (3*m+1)).lower.drive.one
    have e := Ruler.same c (404*(3*m+1)) (-3-↑(404*(3*m+1):Nat)) (by unfold Safe.size;omega)
    rw [frame,frame,Int.sub_add_cancel] at e
    rw [←e,d.1.one] at k
    cases f : r i
    · simp [f,side,Safe.word] at k
    rfl
  rintro ⟨e,rfl⟩
  exact h.long e

theorem Site.exact (h : Site m p r i x q) (b : fits m p) (lt : t<period m p i) :
    (Safe.alarm (3*m+1)).fires (run x t) ↔ t=0 ∧ r i=true ∧ q=0 := by
  by_cases z : t=0
  · subst t
    simp only [run,h.mark,true_and]
  rw [Safe.hit]
  constructor
  · intro a
    by_cases early : t≤404*(3*m)
    · exact (z (gap h.here a.first early)).elim
    have d := h.step.2.here.first
    have u := b i
    have e := gap a (t:=period m p i-t) (by
      rw [←run_add,show t+(period m p i-t)=period m p i by omega]
      exact d) (by unfold period wait;omega)
    omega
  exact fun a => (z a.1).elim

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Report
