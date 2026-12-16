import Rule30.CyclicScanTempoCode

/-! One-site tests before and after the last sender. The timer works in
both directions. A separate one-site control cancels or enables the pulse. -/
namespace Rule30.CyclicScan.Tempo
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

variable {y : Nat → Row} {s n : Nat} {v a c e : Bool} {x : Row}

theorem Route.amend (r : Route y s n v a) {j k : Nat} (date : s=j+k)
    (f : Face (run x k) (station n) c e) :
    Route (Meter.splice y j x) s n c e := by
  subst s
  refine ⟨r.room,?_,by rw [Meter.splice.right];exact f,?_⟩
  · intro i l
    by_cases h : i<j
    · rw [Meter.splice.left h];exact r.prior _ l
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [Meter.splice.right]
    apply r.room.back _ (by omega)
    rw [←run_add,show u+(j+k-(j+u))=k by omega]
    exact f.lower
  intro i
  rw [Nat.add_assoc,Meter.splice.right,Meter.splice.right,run_add]

def trial (y : Nat → Row) (s n : Nat) (v a : Bool) :=
  Meter.splice y s (assign (y s) (station n) v a)

theorem Route.trial (r : Route y s n v a) (u d : Bool) :
    Route (Tempo.trial y s n u d) s n u d :=
  r.amend (k:=0) rfl (r.face.set u d)

def flip (y : Nat → Row) (t : Nat) (j : Int) :=
  Meter.splice y t (CyclicBank.edit (y t) j)

theorem Route.switch (r : Route y s n v a) :
    Route (flip y s (station n+24)) s n v (!a) ∧
    Route (flip y s (station n+6)) s n (!v) a := by
  have g := r.trial v (!a)
  have h := r.trial (!v) a
  rw [Tempo.trial,r.face.single.2] at g
  rw [Tempo.trial,r.face.single.1] at h
  exact ⟨g,h⟩

theorem Route.before (r : Route y s n v a) {j : Nat} (date : s=j+8)
    (h : Entry (y j) (station n+32) (prepare (station n) v) (!a)) :
    Route (flip y j (station n+32)) s n v (!a) := by
  have g := Entry.both (Duet.change.apply h true)
  rw [Duet.change,if_pos rfl,Bool.xor_true,Bool.not_not] at g
  exact r.amend date g

theorem switch (r : Nat) (p : Board) (v : Bool) (w : Input) :
    let s := Gate.stage w.length
    let n := count r w.length p
    let y := run (seed r p v w)
    let d := quick p (Gate.survives w)
    Route (flip y (p.done s) (station n+32)) (panel s p) n v (!d) ∧
    Route (flip y (panel s p) (station n+24)) (panel s p) n v (!d) ∧
    Route (flip y (panel s p) (station n+6)) (panel s p) n (!v) d :=
  ⟨(signal r p v w).before rfl (live r p v w).decideAt,(signal r p v w).switch⟩

end Rule30.CyclicScan.Tempo
