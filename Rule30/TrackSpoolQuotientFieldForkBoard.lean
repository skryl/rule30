import Rule30.TrackSpoolQuotientFieldForkStop

/-!
Start from any Octave program. The physical result chooses the first
control input. The remaining data and instructions are independent of
that result. All clocks and addresses depend only on the two lengths.
-/
namespace Rule30.TrackSpool.Quotient.Field.Fork
open LampStop.Octave
open HiddenTile.Register (detector)
open Grid.Revisit.PhaseCounter.Dock (date)

def convert (i : Fin 8) := incoming (decide (i=1))
def pre (v : List Op) := v ++ compile convert
def age (n : Nat) := 3552*(n+120)+897
def delay (n m : Nat) := ticks m+14986+age n
def head (n m : Nat) := port (delay n m) m+297+1224*↑(n+120:Nat)

def base (v : List Op) (p : Program) :=
  let D := delay v.length p.length
  let j := port D p.length
  tape (head v.length p.length) (pre v) (placePart .ab (j+297) (line j p (cap D)))

def board (i : Fin 8) (v : List Op) (p : Program) :=
  launch (base v p) (head v.length p.length) i

def result (i : Fin 8) (v : List Op) := decide (execute v i=1)

theorem size_pre (v : List Op) : (pre v).length=v.length+120 := by
  rw [pre,List.length_append,LampStop.Octave.size]

theorem apply_pre (i : Fin 8) (v : List Op) : execute (pre v) i=incoming (result i v) := by
  rw [pre,execute_append,correct]
  rfl

theorem start (i : Fin 8) (v : List Op) (p : Program) :
    Stock (run (board i v p) (age v.length)) (delay v.length p.length) (result i v) p := by
  let D := delay v.length p.length
  let j := port D p.length
  obtain ⟨a,b⟩ := starts (base v p) (head v.length p.length) i
  change ∀r,r<head v.length p.length →
    board i v p r=tape (head v.length p.length) (pre v) (placePart .ab (j+297)
      (line j p (cap D))) r at b
  change Edge (board i v p) _ _ _ at a
  obtain ⟨c,d⟩ := flow a b
  rw [size_pre,show head v.length p.length-1224*↑(v.length+120:Nat)=j+297 by
    unfold head;rw [Int.add_sub_cancel]] at c d
  rw [apply_pre] at c
  obtain ⟨s,t⟩ := pass (a:=.ab) c d
  rw [←run_add,show Part.ab.port (j+297)=j by simp only [Part.port,Part.cost];omega] at s t
  exact ⟨s,t⟩

theorem fires (i : Fin 8) (v : List Op) (p : Program) (s : Nat) :
    detector.fires (run (board i v p) s) ↔
      s=date (delay v.length p.length) ∧ eval (result i v) p=true :=
  watch (start i v p) rfl s

theorem values (i : Fin 8) (v : List Op) (u p : Program) (g : Table) (b : Bool) :
    let z := board i v (u++(g,b)::p)
    let t := age v.length+ticks u.length
    let j := port (delay v.length (u++(g,b)::p).length) (p.length+1)
    run z t j=eval (result i v) u ∧ run z t (j-19)=b ∧
    run z (t+emit) (point j)=g (run z t j) (run z t (j-19)) ∧
    run z (t+period) (j-drift)=run z (t+emit) (point j) := by
  have r := local_read (start i v (u++(g,b)::p))
  dsimp only at r ⊢
  simp only [←run_add,←Nat.add_assoc] at r
  exact r

end Rule30.TrackSpool.Quotient.Field.Fork
