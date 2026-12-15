import Rule30.DoubleTapePentTransfer
import Rule30.DoubleTapePentAlter

/-!
X=3 with an arbitrary number of high zero pairs. Map the completed
station label 4 to 0 before launching Y=2. Other labels pass unchanged.
Report when Y underflows. Each of its four writes and the live
request are measured from the same orbit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic.Trial
open Two.Feedback
open Five.Fourth.Edit (Index out)
set_option Elab.async false

def start : Limb := ⟨true,true⟩
def finish : Limb := ⟨false,true⟩
def route (q : State) : State := if q=4 then 0 else q
def signal (q : State) : State := if q=4 then 1 else 0

def script (n : Nat) : Stream := fun i =>
  if i=0 then start.loop true
  else if i≤n then Alter.program
  else if i=n+1 then table route
  else if i=n+2 then finish.loop true
  else table signal

def row (n : Nat) := Report.word (script n) (n+4) 4
def day (n : Nat) := 8756*(n+1)+28454
def Ready (n i : Nat) (x : Row) (q : State) :=
  Down x (Report.lower (script n) (n+4) i) ∧ Mode x q
def Pulse (x : Row) (d : Nat) (q : State) :=
  ∀ t, Report.alarm.fires (run x t) ↔ t=d ∧ 2<(route q).val

def Y (x : Row) := run x 6566
def Z (x : Row) := run (Y x) 8756
def Result (x : Row) (q : State) : Prop :=
  Pent.read x=q ∧ Pent.read (Y x)=route q ∧ finish.Trace true (Y x) (route q) ∧
  Pent.read (Z x)=Limb.failed (route q) 2 ∧
  (value (Limb.observed true (Y x) (Limb.write 3))+(route q).val)%4=2

variable {n i j k t : Nat} {x : Row} {q : State} {v : Loop}

theorem Ready.handoff (a : Ready n i x q) (e : script n i=v) (lt : i<n+4) :
    Down x (v.make (Report.lower (script n) (n+4) (i+1))) := by
  have b := a.1
  rw [Report.lower_next lt,e] at b
  exact b

theorem Ready.before (a : Ready n i (run x j) q) (le : i≤n+4) (small : j≤9292)
    (lt : t<j) : ¬Report.alarm.fires (run x t) := by
  obtain ⟨v,y,d⟩ : ∃ v : Loop, ∃ y, Down (run x j) (v.make y) := by
    rcases Nat.eq_or_lt_of_le le with r|r
    · subst i
      have b := a.1
      rw [Report.lower,Nat.sub_self,Report.load] at b
      exact ⟨_,_,b⟩
    exact ⟨_,_,a.handoff rfl r⟩
  intro h
  exact Report.no_open (v:=v) (t:=j-t) h
    (by rw [←run_add,show t+(j-t)=j by omega];exact d) (by omega)

theorem Ready.delay (a : Ready n i (run x j) q) (le : i≤n+4) (small : j≤9292)
    {r : State} (h : Pulse (run x j) k r) : Pulse x (j+k) r := by
  intro t
  by_cases b : t<j
  · exact iff_of_false (a.before le small b) (by omega)
  have e := h (t-j)
  rw [←run_add,show j+(t-j)=t by omega] at e
  exact e.trans (and_congr (by omega) Iff.rfl)

theorem Ready.last (h : Ready n (n+1) x q) : Result x q ∧ Pulse x 28454 q := by
  have d := h.handoff (v:=table route) (by simp [script];omega) (by omega)
  have a : Ready n (n+2) (run x 6566) (route q) := transfer d h.2
  have d := a.handoff (v:=finish.loop true) (by simp [script];omega) (by omega)
  obtain ⟨r,l,g⟩ := Limb.send (u:=finish) (low:=true) d a.2
  have b : Ready n (n+3) (run (run x 6566) 8756) (Limb.failed (route q) 2) := by
    rw [Limb.initial] at g
    exact ⟨l,g⟩
  have d := b.handoff (v:=table signal) (by simp [script];omega) (by omega)
  have c : Ready n (n+4) (run (run (run x 6566) 8756) 6566)
      (signal (Limb.failed (route q) 2)) := transfer d b.2
  refine ⟨⟨h.2.readout,a.2.readout,r,b.2.readout,?_⟩,?_⟩
  · rw [Y,r.fourth,stage,if_pos rfl,←Five.Fourth.charge (route q)]
    exact Five.Fourth.Flags.difference _ _
  have u : Pulse (run (run (run x 6566) 8756) 6566) 6566 q := by
    intro t
    rw [Report.final c.1 c.2]
    exact and_congr Iff.rfl ((by decide +kernel :
      ∀ v : State, signal (Limb.failed v 2)=0 ↔ 2<v.val) _)
  exact a.delay (by omega) (by omega)
    (b.delay (by omega) (by omega) (c.delay (by omega) (by omega) u))

theorem Ready.higher (h : Ready n (i+1) x q) (lt : i<n) :
    Down x (Alter.program.make (Report.lower (script n) (n+4) (i+2))) :=
  h.handoff (by simp [script,lt];omega) (by omega)

theorem Ready.step (h : Ready n (i+1) x q) (lt : i<n) :
    Ready n (i+2) (run x 8756) q := by
  have t := (Limb.send (u:=Alter.zero) (low:=false) (h.higher lt) h.2).2
  rw [Limb.high,if_pos (by rfl)] at t
  exact t

theorem Ready.continue_at (h : Ready n (i+1) x q) (le : i≤n) :
    Result (run x (8756*(n-i))) q ∧ Pulse x (8756*(n-i)+28454) q := by
  have work (k : Nat) (r : i+k=n) :
      Result (run x (8756*k)) q ∧ Pulse x (8756*k+28454) q := by
    induction k generalizing i x with
    | zero =>
      rw [Nat.add_zero] at r
      subst i
      rw [Nat.mul_zero,run,Nat.zero_add]
      exact h.last
    | succ k ih =>
      have b := h.step (by omega)
      obtain ⟨a,t⟩ := ih b (by omega) (by omega)
      rw [Nat.mul_succ,Nat.add_comm (8756*k),run_add,Nat.add_assoc]
      exact ⟨a,b.delay (by omega) (by omega) t⟩
  exact work _ (by omega)

theorem begin (n : Nat) : Ready n 1 (run (row n) 8756) 3 := by
  have h : Ready n 0 (row n) 4 := ⟨Report.down _ _ _,Report.here _ _ _⟩
  exact (Limb.send (u:=start) (low:=true) (h.handoff (by simp [script]) (by omega)) h.2).2

theorem bank (n j : Nat) (le : j≤n) :
    Ready n (j+1) (run (row n) (8756*(j+1))) 3 := by
  induction j with
  | zero => exact begin _
  | succ j ih =>
    rw [Nat.mul_succ 8756 (j+1),run_add]
    exact (ih (by omega)).step (by omega)

theorem normal (n : Nat) :
    Result (run (row n) (8756*(n+1))) 3 ∧
      ∀ t, Report.alarm.fires (run (row n) t) ↔ t=day n := by
  obtain ⟨a,b⟩ := (begin n).continue_at (by omega)
  rw [Nat.sub_zero,←run_add,show 8756+8756*n=8756*(n+1) by omega] at a
  have v := (begin n).delay (by omega) (by omega) b
  rw [Nat.sub_zero,show 8756+(8756*n+28454)=day n by unfold day;omega] at v
  exact ⟨a,fun t => (v t).trans (and_iff_left (by decide))⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic.Trial
