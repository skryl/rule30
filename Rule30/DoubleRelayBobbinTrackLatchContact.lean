import Rule30.DoubleRelayBobbinTrackContactSensor
import Rule30.DoubleRelayBobbinTrackLatchCompiler

/-! Once the physical singleton marker is found, it returns exactly
every forty literal commands. The control tape is never adjusted for
a lost observation. The time of a marker, with the launch offset
added back, scales by 2^120 on every such return. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Sensor
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Weave (State clock)
set_option Elab.async false

def event (P v : Word) := Contact.sensor (Contact.width (machine P)) (Contact.row (machine P) v)
def visible (P v : Word) (n : Nat) := ∃t,event P v n t

private theorem later (P : Word) (s : State) (i : Nat) (a : (machine P).state s i=(false,[false]))
    (j : Nat) :
    (machine P).state s (i+j)=(decide (j%2=1),[false]) ∧
    clock (machine P).compile s (i+j)=clock (machine P).compile s i+20*j := by
  induction j with
  | zero => exact ⟨a,rfl⟩
  | succ j ih =>
    rw [←Nat.add_assoc,Weave.Machine.state,Weave.clock,Weave.Machine.simulated,
      ih.1,ih.2,Nat.mul_succ,Nat.add_assoc]
    cases h : decide (j%2=1)
    · rw [decide_eq_true (show (j+1)%2=1 by
        have := of_decide_eq_false h;omega)]
      exact ⟨rfl,rfl⟩
    rw [decide_eq_false (show ¬(j+1)%2=1 by
      have := of_decide_eq_true h;omega)]
    exact ⟨rfl,rfl⟩

theorem cadence {P v : Word} {n : Nat} (h : visible P v n) (j : Nat) :
    visible P v (n+j) ↔ j%40=0 := by
  obtain ⟨i,rfl,a⟩ := (Contact.sensorDate (machine P) v n).mp h
  rw [visible,event,Contact.sensorDate]
  constructor
  · rintro ⟨l,e,b⟩
    by_cases r : i≤l
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le r
      obtain ⟨f,g⟩ := later P (false,v) i a k
      rw [g] at e
      rw [f] at b
      have : ¬k%2=1 := of_decide_eq_false (congrArg Prod.fst b)
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge r)
    rw [(later P _ l b k).2] at e
    omega
  intro b
  obtain ⟨f,g⟩ := later P (false,v) i a (j/20)
  refine ⟨_,?_,f.trans ?_⟩
  · rw [g];omega
  rw [decide_eq_false (show ¬j/20%2=1 by omega)]

def offset (P v : Word) :=
  (Queue.panel (Weave.program (machine P).compile)).P*Queue.launch 0 (Weave.input v)

theorem scale {P v : Word} {n t : Nat} (h : event P v n t) :
    ∃u,event P v (n+40) u ∧ u+offset P v=(t+offset P v)*2^120 := by
  obtain ⟨u,e⟩ := (cadence (P:=P) (v:=v) (n:=n) ⟨t,h⟩ 40).mpr rfl
  refine ⟨u,e,?_⟩
  unfold offset
  rw [(Contact.geometry (machine P) v e).2,(Contact.geometry (machine P) v h).2,
    show 3*(n+40)=3*n+120 by omega,Nat.pow_add,Nat.mul_right_comm _ (2^120),
    Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]

variable {α : Type} (a : Alphabet α) (c : Controller α)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {w : List α} (hw : w≠[])
    (safe : ∀n,iterateSource (Track.step c) w n≠[] → Ready c (iterateSource (Track.step c) w n))

include ne hw safe
theorem exact_iff :
    (∃n,visible (strip a c) (input a c w) n) ↔ Halts (Track.step c) (·=[]) w :=
  (Contact.registered _ _).trans (singleton_iff a c ne hw safe)

theorem recurring :
    (∃n,∀j,visible (strip a c) (input a c w) (n+j) ↔ j%40=0) ↔
      Halts (Track.step c) (·=[]) w := by
  rw [←exact_iff a c ne hw safe]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨_,(h 0).mpr rfl⟩
  rintro ⟨n,h⟩
  exact ⟨n,cadence h⟩

theorem retry (k : Nat) :
    (∃n t,k≤n ∧ n≤t ∧ event (strip a c) (input a c w) n t) ↔
      Halts (Track.step c) (·=[]) w := by
  rw [←exact_iff a c ne hw safe]
  constructor
  · rintro ⟨n,t,_,_,h⟩
    exact ⟨n,t,h⟩
  rintro ⟨n,h⟩
  obtain ⟨t,e⟩ := (cadence h (40*k)).mpr (by omega)
  exact ⟨_,t,by omega,(Contact.geometry _ _ e).1,e⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Sensor
