import Rule30.DoubleRelayBobbinTrackSoloHear

/-! For a fixed eight-rule alphabet, one stationary listener reads every generated command and names the exact moving dates of every marker, for any two-counter program and initial state. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

open Locator.Probe (field)

variable {P v : Word} {H : Prop} {f : End.Code} {n t g B : Nat}
local notation "A" => Latch.table P
local notation "W" => Weave.input v
local notation "C" => column (field A g W)

theorem identifies (e : Latch.Emitter P v H) (l : 1<v.length) (a : f.accept W) :
    pulse A g f C n=true ∧ (Queue.panel A).P*drive A g f C n=t ↔
      Latch.Sensor.event P v n t := by
  have h : ∀j,Retry.tape A W j≠[] := e.ongoing
  rw [pulse,Bool.and_eq_true,decide_eq_true_eq,and_iff_left (valid a h g (n+1)).good]
  exact precise l a (valid a h g n)

theorem noticed (e : Latch.Emitter P v H) (l : 1<v.length) (a : f.accept W) :
    pulse A g f C n=true ↔ Latch.Sensor.visible P v n := by
  constructor
  · intro b
    exact ⟨_,(identifies e l a).mp ⟨b,rfl⟩⟩
  rintro ⟨u,o⟩
  exact ((identifies (g:=g) e l a).mpr o).1

namespace Fixed

open Latch.Script (program board)
open Locator.Fixed (raw)
open Locator.Probe (east)

def decoder := End.clock Latch.Script.alphabet Latch.Script.controller

variable {m : Nat} (q : Bobbin.Script.Table m) (c : Bobbin.Script.State m)
local notation "U" => Latch.Script.tape q c
local notation "T" => Queue.stamp program U
local notation "X" => board q c
local notation "D" => List.length (Queue.data program)
local notation "G" => east program

theorem accepts : decoder.accept U :=
  End.accepted Latch.Script.alphabet Latch.Script.controller (Latch.Script.cells q c)

theorem every (g i t : Nat) :
    let b := column (field program g U)
    report program g decoder b (date program g i)=true ∧
      (Queue.panel program).P*drive program g decoder b i=t ↔
    Contact.sensor D X i t := by
  dsimp only
  rw [isolated]
  exact identifies (Latch.Script.correct q c) (Locator.Probe.long _ _ _) (accepts q c)

theorem early (g i t : Nat) (l : g≤(Queue.panel program).P)
    (d : Contact.sensor D X i t) :
    2396745*date program g i<t :=
  margin (P:=Latch.Script.P) (v:=Latch.Script.word q c) (Locator.Probe.long _ _ _) d l

theorem controls (g i : Nat) : some (answer program g decoder
    (column (field program g U)) i)=(Retry.tape program U i).head? :=
  answers (accepts q c) (p:=program) (Latch.Script.correct q c).ongoing g i

theorem intrinsic {s : Nat} (e : s≤T) (B : Nat) :
    hear program decoder (column (run (raw q c) s)) B=true ↔
    ∃i,s+B=T+date program G i ∧ Latch.Sensor.visible Latch.Script.P (Latch.Script.word q c) i := by
  rw [raw,release e,reported]
  have k (i : Nat) : pulse program G decoder (column (field program G U)) i=true ↔
      Latch.Sensor.visible Latch.Script.P (Latch.Script.word q c) i :=
    noticed (Latch.Script.correct q c) (Locator.Probe.long _ _ _) (accepts q c)
  constructor
  · rintro ⟨h,i,u,b⟩
    exact ⟨i,by omega,(k i).mp b⟩
  rintro ⟨i,u,b⟩
  exact ⟨by omega,i,by omega,(k i).mpr b⟩

theorem machine {s : Nat} (e : s≤T) :
    (∃B,hear program decoder (column (run (raw q c) s)) B=true) ↔
      Halts (Two.step q) (Two.stopped q) c := by
  rw [←(Latch.Script.correct q c).moving]
  constructor
  · rintro ⟨B,b⟩
    obtain ⟨i,_,h⟩ := (intrinsic q c e B).mp b
    exact ⟨i,h⟩
  rintro ⟨i,h⟩
  exact ⟨T-s+date program G i,(intrinsic q c e _).mpr ⟨i,by omega,h⟩⟩

theorem recurrent {s : Nat} (e : s≤T) :
    (∀k,∃B,k≤B ∧ hear program decoder (column (run (raw q c) s)) B=true) ↔
      Halts (Two.step q) (Two.stopped q) c := by
  constructor
  · intro h
    obtain ⟨B,_,d⟩ := h 0
    exact (machine q c e).mp ⟨B,d⟩
  intro h k
  obtain ⟨i,t,u,_,l⟩ := ((Latch.Script.correct q c).repeated k).mpr h
  have d := (bound program G i).1
  exact ⟨T-s+date program G i,by omega,(intrinsic q c e _).mpr ⟨i,by omega,t,l⟩⟩

/-- The positive tail has exactly one report every forty commands.
Other ticks are covered by `intrinsic`. -/
theorem train {s : Nat} (e : s≤T) :
    (∃i,∀j,hear program decoder (column (run (raw q c) s)) (T-s+date program G (i+j))=true ↔
      j%40=0) ↔ Halts (Two.step q) (Two.stopped q) c := by
  rw [←Latch.Script.recurring q c]
  apply exists_congr
  intro i
  apply forall_congr'
  intro j
  refine iff_congr ?_ Iff.rfl
  rw [intrinsic q c e]
  constructor
  · rintro ⟨k,d,h⟩
    have r : date program G (i+j)=date program G k := by omega
    rcases Nat.lt_trichotomy (i+j) k with l|l|l
    · exact False.elim ((Nat.ne_of_lt (later program G l)) r)
    · rwa [l]
    exact False.elim ((Nat.ne_of_lt (later program G l)) r.symm)
  exact fun h => ⟨_,by omega,h⟩
end Fixed

end Rule30.DoubleRelay.Bobbin.Track.Solo
