import Rule30.DoubleTapeQuadReportRun

/-! All finite programs and input states share a fixed period-101 left
exterior and a blank right exterior. The patch length is linear in time. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Report
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false

variable {p : Stream} {q : State} {n : Nat}

def erase (p : Stream) (n : Nat) := time p n+404*24

theorem terminal (p : Stream) (n : Nat) (q : State) :
    let y := run (word p n q) (erase p n)
    Three.Down y Three.Finish.last ∧ ∃ s, Three.Mode y s := by
  obtain ⟨a,b⟩ := prepared (Nat.le_refl n) p q
  obtain ⟨u,v⟩ := finish a b
  dsimp only
  rw [erase,time,run_add,run_add]
  exact Three.Finish.consume (s:=Three.Safe.word) (n:=24) (i:=0) u v

theorem blank (p : Stream) (n : Nat) (q : State) {j : Int} (hi : 33≤j) : word p n q j=false := by
  rw [word,if_neg (by omega),Quad.blank _ _ hi]

def size (t : Nat) := Seal.size 33 t

def encoder (p : List Bool → Stream) (n : List Bool → Nat) (q : List Bool → State) :=
  Seal.encode 33 (fun w => word (p w) (n w) (q w)) (fun w => erase (p w) (n w))

theorem physical (p : List Bool → Stream) (n : List Bool → Nat) (q : List Bool → State)
    (w : List Bool) : (encoder p n q).row w=word (p w) (n w) (q w) :=
  Seal.physical w (fun _ => blank _ _ _) (terminal _ _ _)

theorem linear (t : Nat) : 51*t/5+6137≤size t ∧ size t≤51*t/5+6218 := by
  unfold size
  have := Seal.linear 33 t
  omega

theorem output (p : List Bool → Stream) (n : List Bool → Nat) (q : List Bool → State)
    (w : List Bool) (h : fits (p w) (n w)) (t : Nat) :
    alarm.fires (run ((encoder p n q).row w) t) ↔
      t=time (p w) (n w) ∧ Stream.state (p w) (q w) (n w)=0 := by
  rw [physical]
  exact exact_time h (q w) t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Report
