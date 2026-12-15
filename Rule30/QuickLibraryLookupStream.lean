import Rule30.QuickLibraryLookupEncoding

/-!
After the first contact the moving pulse continues west. Every
72 ticks the next lower cell supplies another dual-rail answer.
-/
namespace Rule30.Quick.Seven.Library.Braid.Lookup
open Packet Pace

theorem Wave.more {x : Row} {j : Int} {p : Table} {n k : Nat}
    (h : Wave x j p (n+k)) : Wave (run x (72*k)) (j-24*↑k) p n := by
  induction k generalizing x j with
  | zero => simpa [run]
  | succ k ih =>
    rw [show 72*(k+1)=72+72*k by omega,run_add,
      show j-24*↑(k+1:Nat)=j-24-24*↑k by omega]
    exact ih h.advance.1

theorem continued (a : Bool) (s : List Record) (p : Table) (k : Nat) :
    Wave (run (row a s p) (contact a s+72*k)) (-24*↑k)
      (shifted p k) (score a s+1) := by
  obtain ⟨pulse,guard⟩ := (loaded a s p).arrive
  have timing := script_time a s
  have bound := score_bound a s
  have bed := ((table a s p k).after guard).phase (q:=11) (by unfold entry;omega)
  have w : Wave (run (row a s p) (entry a s)) (25+↑(entry a s)) (shifted p k)
      (score a s+k+1+skipCount a s) := by
    rw [show score a s+k+1+skipCount a s=capacity s.length+k by unfold skipCount capacity;omega]
    exact ⟨pulse,bed⟩
  have w' := (w.travel (by unfold entry skipCount;omega)).1
  rw [contact,run_add,run_add (row a s p) (entry a s) (72*skipCount a s),
    show -24*↑k=(0:Int)-24*↑k by omega]
  rw [show score a s+k+1=score a s+1+k by omega] at w'
  exact w'.more

theorem stream (a : Bool) (s : List Record) (p : Table) (k : Nat) :
    let x := machine.row (encode a s p)
    let t := contact a s+72*k
    let j : Int := -24*↑k
    let b := extend p (↑(score a s)-↑k)
    Has (run x t) j 10 Pace.pulse ∧ run x (t+1) (j-10)=b ∧
      run x (t+13) (j-1)=(!b) ∧ run x (t+13) j=b := by
  have w := continued a s p k
  have bed := w.bed
  rw [cells] at bed
  rw [encoded]
  simp only
  rw [run_add (row a s p) (contact a s+72*k) 1,run_add (row a s p) (contact a s+72*k) 13]
  exact ⟨w.tag,pulse_read (b:=shifted p k (score a s)) bed.head w.tag⟩

end Rule30.Quick.Seven.Library.Braid.Lookup
