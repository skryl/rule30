import Rule30.CopperGuardSuffixPunctual

/-!
A search with two natural-number advice constants, implementable using
only finite source executions. Neither the certificate nor the decision
test evaluates an observer or the moving Rule 30 orbit.
-/
namespace Rule30.Copper.GuardSuffix
variable {m : Nat}
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open TrackSignal.Span (stride clock Walk Report Action)
open Queue.Binary (age)
open DoubleRelay.Bobbin
open TrackSignal (atRank table)
open TrackSignal.Span (picture)
open Queue.Flare.Focus.Path (live)

structure Job where
  n : Nat
  p : Fin n → Two.Instr (Fin n)
  z : Two.Config (Fin n)

def Job.halts (x : Job) := Halts (Two.step x.p) (Two.stopped x.p) x.z

variable (P : Word) (f : Job → Word) (x : Job) (u : Nat) (xs : List (Job × Nat))

def dates : Calendar Job Nat where
  start y := (span P).clock (Weave.input (f y))
  date z := stamp P z.2
  valid z := ticket P (f z.1) z.2

def answer : Bool := (List.range ((dates P f).limit u xs+1)).any (ticket P (f x))

def Effective (m : Nat) :=
  ∃ k≤m, ∃ a, ∀ y, (∃ t ys, (dates P f).check k a y t ys=true) ∧
  ∀ t ys, (dates P f).check k a y t ys=true → (answer P f y t ys=true ↔ y.halts)

def Compiles := ∀y, Weave.Stops (Track.machine P).compile (false,f y) ↔ y.halts

theorem test (v : Compiles P f)
    (b : ∀ j, (dates P f).valid (x,j)=true → (dates P f).date (x,j)≤(dates P f).limit u xs) :
    answer P f x u xs=true ↔ x.halts := by
  rw [answer,List.any_eq_true,←v x,←outcome]
  constructor
  · rintro ⟨j,_,e⟩
    exact ⟨j,e⟩
  rintro ⟨j,e⟩
  have l : j≤(dates P f).limit u xs := Nat.le_trans (stamp_ge P j) (b j e)
  exact ⟨j,List.mem_range.mpr (by omega),e⟩

theorem effective (v : Compiles P f) (d : (dates P f).Deadline m) : Effective P f m := by
  obtain ⟨k,l,a,r⟩ := d
  exact ⟨k,l,a,fun y => ⟨(r y).1,fun t ys b => test _ _ _ _ _ v ((r y).2 t ys b)⟩⟩

def Punctual (s : Sensor m) := ∀ y j, ticket P (f y) j=true →
    Strike (master s (span P)) (entry s (span P) (Weave.input (f y))) (stamp P j)

theorem search (v : Compiles P f) (s : Sensor m) (h : Punctual P f s) : Effective P f m := by
  apply effective P f v
  apply (dates P f).finite (master s (span P)) (fun y => entry s (span P) (Weave.input (f y)))
  exact ⟨fun _ => rfl,fun z => h z.1 z.2⟩

theorem authorize (v : Compiles P f) (g : Gate m)
    (h : ∀ y, Weave.Stops (Track.machine P).compile (false,f y) →
      Authenticates g P (Weave.input (f y))) : Effective P f m := by
  apply search _ _ v (monitor g (probe P))
  intro y j e
  exact punctual _ _ _ (h y ((outcome _ _).mp ⟨j,e⟩)) j e

end Rule30.Copper.GuardSuffix
