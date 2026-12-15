import Rule30.ForwardLoomToggleCode
import Rule30.CompassTriadFinite

/-! For one fixed positive Relay source, a left-to-right finite
automaton cannot determine the physical alarm from the literal finite
patches. The distances on either side are independent. -/
namespace Rule30.ForwardLoom.Toggle
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (depth tape)
open Rotor.Front.Pair.Compass (Triad.numbers)

def gap (j : Nat) := List.ofFn (fun i : Fin (143*j) => bit (47+↑i.val))

theorem halves (t j k : Nat) : low t j k=low t 0 k ++ gap j := by
  apply List.ext_getElem
  · simp only [low,gap,List.length_append,List.length_ofFn,Nat.mul_zero,Nat.add_zero]
  intro i hi hu
  by_cases e : i<(low t 0 k).length
  · rw [List.getElem_append_left e]
    simp only [low,List.getElem_ofFn]
  rw [List.getElem_append_right (by omega)]
  simp only [low,gap,List.getElem_ofFn,List.length_ofFn,Nat.mul_zero,Nat.add_zero] at *
  have a : pad t k≤i := by
    rw [low,List.length_ofFn,Nat.mul_zero,Nat.add_zero] at e
    omega
  rw [common _ _ (by dsimp [origin,ray];omega),plain]
  apply same
  dsimp [origin,due]
  omega

theorem sides (m j k : Nat) :
    (code j k).data (tape m true)=low (depth m) 0 k ++
      (gap j ++ Relay.code.data (tape m true)) := by
  change low ((tape m true).length-1) j k ++ _=_
  rw [Relay.length,Nat.add_sub_cancel,halves,List.append_assoc]

theorem distinguish {S : Type} (m : Nat) (start : S) (read : S → Bool → S) (done : S → Bool)
    (good : ∀ j k, done (((code j k).data (tape m true)).foldl read start)=true ↔
      Prefix.alarm.eventually ((code j k).row (tape m true))) :
    ∀ i j, (low (depth m) 0 (2*i)).foldl read start=(low (depth m) 0 (2*j)).foldl read start →
      i=j := by
  have apart (i j : Nat) (e : i<j)
      (q : (low (depth m) 0 (2*i)).foldl read start=(low (depth m) 0 (2*j)).foldl read start) :
      False := by
    have a := (good (2*j) (2*j)).mpr ((criterion ..).mpr
      ⟨rfl,Or.inr ⟨rfl,by omega⟩⟩)
    rw [sides,List.foldl_append,←q,←List.foldl_append,←sides] at a
    have b := ((criterion ..).mp ((good _ _).mp a)).2
    dsimp [allows] at b
    omega
  intro i j u
  rcases Nat.lt_trichotomy i j with e|e|e
  · exact False.elim (apart i j e u)
  · exact e
  exact False.elim (apart j i e u.symm)

theorem nonregular (m N : Nat) (start : Fin N) (read : Fin N → Bool → Fin N)
    (done : Fin N → Bool)
    (good : ∀ j k, done (((code j k).data (tape m true)).foldl read start)=true ↔
      Prefix.alarm.eventually ((code j k).row (tape m true))) : False := by
  let f := fun i => (low (depth m) 0 (2*i)).foldl read start
  have h := Triad.numbers (fun i => (f i).val) (N+1) N (fun i _ => (f i).isLt)
    (fun i j _ _ h => distinguish m start read done good i j (Fin.ext h))
  omega

end Rule30.ForwardLoom.Toggle
