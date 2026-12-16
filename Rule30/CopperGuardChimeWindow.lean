import Rule30.CopperGuardChimeThreshold
import Rule30.Locality
/-!
A single fixed Boolean predicate of 24 adjacent cells tests for
a clock loss. The temporal implementation stores eleven pairs.
-/
namespace Rule30.Copper.GuardChime
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open ForwardLoom.Echo (reading western)
open Plan.Packed (pack pack_bit pack_lt)

abbrev Strip := Fin 24 → Bool

def readRow (x : Row) : Strip := fun i => x (↑i.val-11)

def fill (u : Strip) : Row := fun i =>
  if h : (i+11).toNat<24 then u ⟨(i+11).toNat,h⟩ else false

def flag (u : Strip) : Bool :=
  decide (reading (fill u) 0 0≠reading (fill u) 0 11)

theorem near (x : Row) (i : Int) (l : -11≤i) (r : i≤12) : fill (readRow x) i=x i := by
  rw [fill,dif_pos (by omega),readRow]
  congr 1
  change ↑(i+11).toNat-11=i
  omega

theorem crop (x : Row) (t : Nat) :
    flag (readRow (run x t))=true ↔ heard x t := by
  have q (i : Int) (l : 0≤i) (r : i≤1) :
      run (fill (readRow (run x t))) 11 i=run x (t+11) i := by
    rw [run_add]
    exact light_cone (fun j a b => near _ j (by omega) (by omega))
  have e (i : Int) (l : 0≤i) (r : i≤1) :
      run (fill (readRow (run x t))) 0 i=run x t i := near _ i (by omega) (by omega)
  rw [flag,decide_eq_true_eq,heard,reading,reading,reading,reading,
      q _ (by decide) (by decide),q _ (by decide) (by decide),
      e _ (by decide) (by decide),e _ (by decide) (by decide)]

theorem suffix (x : Row) (v : Nat) :
    (∃t,flag (readRow (run (run x v) t))=true) ↔ Reports x v := by
  simp only [←run_add,crop]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,Nat.le_add_right _ _,h⟩
  rintro ⟨t,l,h⟩
  exact ⟨t-v,by rwa [Nat.add_sub_of_le l]⟩

end Rule30.Copper.GuardChime
