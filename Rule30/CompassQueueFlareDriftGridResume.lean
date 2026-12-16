import Rule30.CompassQueueFlareDriftGridRestart

/-! A single edit produces every later command from any even instant of either marked computation. This includes the first wholly generated queue. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {b : Bool}

open Center.Reverse (word)
open Packet (Has)
variable {a : Int} {k : Nat}

def readRow (m : Nat) (x : Row) :=
  match find m x with
  | none => display m x
  | some r => if long m r (phaseBit x r) then Scan.state m r else short m r

theorem decode (l : i≤m) (e : k≤limit m i b)
    (h : Reading x (limit m i b-k) (odd k)) :
    readRow m x=Scan.source (variant m i b) k ∧ delay m x=858 := by
  have u : find m x=some (limit m i b-k) := by
    rw [find,if_pos h.1.1,found h.1 (by unfold limit span Scan.span;split <;> omega)]
  rw [readRow,delay,u]
  simp only [h.2,recover e]
  constructor
  · cases b
    · exact (calculated l e).symm
    exact (Scan.written l e).symm
  rfl

theorem originalRead (l : i≤m) (e : k≤limit m i b) :
    readRow m (run (both.row (variant m i b)) (date k))=Scan.source (variant m i b) k :=
  (decode l e ((release l b).digital e)).1

theorem resume (h : Pending x j (limit m i b-k)) (l : i≤m)
    (a : k%2=0) (g : k≤limit m i b) :
    let w := variant m i b
    let q := limit m i b-k
    let y := edit x j q
    let seen := fun r => readRow m (run y (858*r))
    (∀r≤q,seen r=Scan.source w (k+r) ∧ delay m (run y (858*r))=858) ∧
    First (fun r => CTS.halted (seen r)) q ∧
    First (double (after x j q)) (date (j+q)) := by
  dsimp only
  have r : ∀r≤limit m i b-k,
      readRow m (run (edit x j (limit m i b-k)) (858*r))=Scan.source (variant m i b) (k+r) ∧
      delay m (run (edit x j (limit m i b-k)) (858*r))=858 := by
    intro r e
    have f := h.2.all e
    rw [show limit m i b-k-r=limit m i b-(k+r) by omega,
      show odd r=odd (k+r) by unfold odd;rw [show (k+r)%2=r%2 by omega]] at f
    exact decode l (by omega) f
  have f := (full l b).2.1
  refine ⟨r,⟨?_,?_⟩,h.impact.first⟩
  · dsimp only;rw [(r _ (Nat.le_refl _)).1,Nat.add_sub_of_le g];exact f.1
  intro u e
  dsimp only;rw [(r _ (by omega)).1]
  exact f.2 _ (by omega)

theorem rewriteGenerated (l : i≤m) (b : Bool) (j : Nat) :
    let q := limit m i b-(2*m+2)
    let y := edit bare j q
    let seen := fun r => readRow m (run y (858*r))
    seen 0=Scan.low (Scan.pairs i ++ (writtenMark b ++ Scan.pairs (m-i))) ∧
    seen (2*i)=Scan.low (writtenMark b ++ Scan.pairs m) ∧
    seen (2*i+1)=Scan.high ((writtenMark b).tail ++ Scan.pairs m) ∧
    First (fun r => CTS.halted (seen r)) q ∧
    First (double (after bare j q)) (date (j+q)) := by
  have g : 2*m+2+2*i+1≤limit m i b := by unfold limit span Scan.span;split <;> omega
  have e := resume (k:=2*m+2) (i:=i) (m:=m) (b:=b) (unmarked j _) l (by omega) (by omega)
  have f := front l b
  have p := (full l b).1
  dsimp only at e f ⊢
  rw [p _ (by omega),p _ (by omega),p _ g] at f
  rw [(e.1 0 (by omega)).1,(e.1 (2*i) (by omega)).1,(e.1 (2*i+1) (by omega)).1,←Nat.add_assoc]
  exact ⟨f.1,f.2.1,f.2.2,e.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
