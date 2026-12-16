import Rule30.QueueVetoRidgeRead

/-! The same one-site detector on every width. The remote program
data cannot affect any sample through either absorbing decision. -/
namespace Rule30.QueueVeto.Ridge
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Race (answer due)

def row (a b : Bool) (w : Word) := (install a b w).raw
def movie (a b : Bool) (w : Word) (i j : Bool) :=
  Race.film (row a b w) (Race.pulses a i j)
def column (a b : Bool) (w : Word) (i j : Bool) (t : Nat) := movie a b w i j t 17

variable (a b : Bool) (w : Word) (i j : Bool)

theorem sameFilm (t : Nat) (x : Int) (l : (t:Int)-844≤x) :
    movie a b w i j t x=Race.movie a b i j t x := by
  have z : Top (row a b w) (-↑(844:Nat)) (Race.Packed.seed a b 6) := by
    intro k
    rw [row,(install a b w).upper _ (by omega)]
    exact Race.Packed.packed a b 6 k
  have h := Race.Packed.tracked z (Race.pulses a i j) t (x-(t-844:Int)).toNat
  have e := Race.Packed.atTime a b i j t (x-(t-844:Int)).toNat
  have g := h.trans e.symm
  rwa [show (t:Int)-↑(844:Nat)+((↑(x-(t-844:Int)).toNat):Int)=x by omega] at g

theorem firstRead : movie a b w i j 16 51=a :=
  (sameFilm _ _ _ _ _ _ _ (by decide)).trans (Race.firstRead a b i j)

theorem secondRead :
    movie a b w i j (due (a ^^ i)) (34+↑(due (a ^^ i)))=b :=
  (sameFilm _ _ _ _ _ _ _ (by omega)).trans (Race.secondRead a b i j)

theorem before (t : Nat) (l : t≤862) :
    Race.Monitor.read (column a b w i j) t=Race.Monitor.read (Race.column a b i j) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Race.Monitor.read,Race.Monitor.read,ih (by omega),column,Race.column,
      sameFilm _ _ _ _ _ _ _ (by omega)]

theorem audit :
    Race.Monitor.Decides (column a b w i j) (Race.completion a b i j) (Race.expected a b i j) := by
  have h := (Race.actual a b i j).1
  rw [Race.Monitor.Decides,before _ _ _ _ _ _ (by omega),before _ _ _ _ _ _ (by omega)]
  exact Race.decides a b i j

theorem causal :
    Race.Monitor.accepts (column a b w i j) ↔
    Halts CTS.next CTS.halted (second a b w (a ^^ i) (b ^^ j)) :=
  (audit a b w i j).exact.trans (continuation a b w _ _).symm

theorem natural (t : Nat) : movie a b w false false t=run (row a b w) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold movie at *
    rw [Race.film,ih,run]
    simp [Race.pulses,Race.edit]

theorem ordinary :
    Race.Monitor.Decides (Race.readout (row a b w)) (Race.completion a b false false)
      (answer a b) := by
  have h := audit a b w false false
  have g : column a b w false false=Race.readout (row a b w) := by
    funext t
    rw [column,natural,Race.readout]
  rw [g,Race.expected,Bool.xor_false,Bool.xor_false] at h
  exact h

theorem exactAlarm : Race.alarm (row a b w) ↔ Halts CTS.next CTS.halted (initial a b w) :=
  (ordinary a b w).exact.trans (halts a b w).symm

theorem exactRace : Race.wins (row a b w) ↔ Halts CTS.next CTS.halted (initial a b w) := by
  have h := (ordinary a b w).word (by cases a <;> cases b <;> decide)
  rw [halts]
  constructor
  · rintro ⟨u,g⟩
    exact (h.unique g).2
  intro v
  exact ⟨_,v ▸ h⟩

end Rule30.QueueVeto.Ridge
