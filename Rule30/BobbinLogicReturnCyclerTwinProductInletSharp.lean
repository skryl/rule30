import Rule30.BobbinLogicReturnCyclerTwinProductInlet

/-! Sharpness of the phase capacity bound, with arbitrary nonnegative
slopes and offsets. The installed table is consumed in one call. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product.Tail.Inlet
open Calls.Tail
open Calls.Tail.Trio (Site)
open Action (rep)
open Drift (Sends flat)
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

def rest (d : Table) (i : Site) :=
  (Trio.entering i).tail ++ stage i (mode d i) ++ flat (15 * delay d i + 9) ++ path

theorem profile (d : Table) (v : Tape) (i : Site) (x : Nat) :
    Sends (0::rest d i) (rep Trio.unit (5*x+Trio.digit i) ++ install d v)
      (rest d i ++ [0]) (rep Trio.unit (image d i x) ++ v) := by
  let k := delay d i
  let z := (d i).2
  let y := quota (mode d i) x
  have a := (retained i (mode d i) x).join (chosen d i v)
  rw [controller,←List.append_assoc] at a
  have b := Sends.join (bank k y z) (wake k (script v))
  have c := (readback k y z).join (Drift.realizes path (path.tail ++ [0]) v rfl)
  have g := (a.thenRun b).thenRun c
  have r : 0::(Trio.entering i).tail = Trio.entering i := by
    clear a b c g y k z
    decide +revert
  have f : (3:Digit)::path.tail = path := rfl
  have p : (4:Digit)::flat (15*k+8) = flat (15*k+9) := List.replicate_succ.symm
  rw [outlet,prefixPath, List.append_assoc _ [4],List.singleton_append,←List.cons_append,p,←List.append_assoc _ _ [3],
    List.append_assoc _ [3],List.singleton_append,←List.cons_append,f] at g
  rw [rest,←List.cons_append,←List.cons_append,←List.cons_append,r,
      List.append_assoc _ path,←productValue]
  exact g

def low (i : Site) : Digit := ⟨Trio.digit i, by decide +revert⟩

theorem routes (d : Table) (v : Tape) (i : Site) :
    Routes (install d v) (low i) := by
  refine ⟨rest d i,0,(d i).1,rep Trio.unit (d i).2 ++ v,?_,?_⟩
  · apply Calls.Ages.Fold.exactPath
    simpa only [image,Nat.mul_zero,Nat.zero_add,low] using profile d v i 0
  · apply Calls.Ages.Fold.exactPath
    have h := profile d v i 1
    rw [image,Nat.mul_one,Nat.mul_one,rep.add _ (d i).1,List.append_assoc] at h
    exact h

theorem sharp (d : Table) (v : Tape) (r : Digit) :
    Routes (install d v) r ↔ r = 1 ∨ r = 3 ∨ r = 4 := by
  have a : Routes (install d v) 1 := routes d v 1
  have b : Routes (install d v) 3 := routes d v 0
  have c : Routes (install d v) 4 := routes d v 2
  obtain ⟨_,j,k⟩ := saturated a b c
  constructor
  · intro h
    exact (show ∀i : Digit, i≠0 → i≠2 → i=1 ∨ i=3 ∨ i=4 by decide) r
      (fun e => j (e ▸ h)) (fun e => k (e ▸ h))
  rintro (rfl|rfl|rfl)
  · exact a
  · exact b
  · exact c

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product.Tail.Inlet
