import Rule30.QuickLibrarySteerStandbyTapAlarm

namespace Rule30.Quick.Seven.Library.Steer.Standby.Tap
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! Two installations with the same arbitrary eastern tail.
They differ only at site 4. Both initially read a high at site 2.
One is quiet forever, the other signals on the second visit. -/

def row (b : Bool) (u : Row) : Row :=
  fun j => if j=4 then b else install true u j

theorem common (u : Row) (i : Int) (e : i≠4) : row false u i=row true u i := by
  rw [row,row,if_neg e,if_neg e]

theorem free (b : Bool) (u : Row) (i : Int) (l : 10≤i) : row b u i=u (i-10) := by
  rw [row,if_neg (by omega),install,if_neg (by omega),if_neg (by omega)]

theorem ready (b : Bool) (u : Row) : Head (row b u) := by
  refine ⟨?_,rfl,rfl⟩
  intro k
  rw [row,if_neg (by omega)]
  exact (loaded true u).clock k

theorem sealed (u : Row) (n : Nat) : run (row false u) (18*n) 2=true := by
  have p : row false u=install true u := by
    funext i
    by_cases e : i=4
    · subst i;rfl
    rw [row,if_neg e]
  rw [p]
  have a : Board (run (install true u) (18*n)) true := by
    induction n with
    | zero => exact loaded _ _
    | succ n ih =>
      rw [Nat.mul_succ,run_add,←frame_zero]
      exact ih.next 0
  exact (a.label 2 (by decide)).symm

theorem silent (u : Row) (t : Nat) : ¬triple (row false u) t := by
  intro p
  obtain ⟨k,b⟩ := (ready false u).alarm.mp ⟨t,p⟩
  rw [sealed] at b
  contradiction

theorem second (u : Row) : run (row true u) 18 2=false := by
  have h : Has (row true u) (-18) 28 0xef71b12 := by
    have a : ∀j : Fin 28,(0xef71b12:Nat).testBit j.val=
        row true (fun _ => false) (-18+↑j.val) := by decide +kernel
    intro k l
    refine (a ⟨k,l⟩).trans ?_
    dsimp only [row,install]
    rw [if_pos (show -18+(k:Int)<10 by omega),if_pos (show -18+(k:Int)<10 by omega)]
  have a := Cone.choices (t:=18) (m:=3) (s:=[1]) h (by decide +kernel)
  simp only [List.mem_singleton,exists_eq_left] at a
  exact (a 2 (by decide)).symm

theorem signal (u : Row) : triple (row true u) 16 ∧ ∀t<16,¬triple (row true u) t := by
  apply (ready true u).first (n:=1) _ (second u)
  intro k l
  rw [show k=0 by omega];rfl

end Rule30.Quick.Seven.Library.Steer.Standby.Tap
