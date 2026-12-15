import Rule30.CompassBellApertureSevenRotorRejoin

namespace Rule30.Watched.Control.Seven.Edge.Anchor
open Scan ScanHead

variable {s : Row} {L R d i : Nat} {x : Line}

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem Mirror.indicator (g : Mirror s L R d x) (u : 16≤d) (a : d%7=6)
    (l : 1<i) (r : i≤15*R+d) (b : Bool) (w : s i=(!b)) (q : ¬alarm.fires s) :
    ∃ j c z m, table.Clear (table.state 0 (frame L R d x)) j c ∧
      Fires 6 (binary (!b) false) c ∧
      table.Clear (CTS.next c) m (table.state 0 (frame L R (d+1) z)) ∧
      Mirror (step s) L R (d+1) z := by
  have v : d+L+i<width L R d := by unfold width;omega
  obtain ⟨c,p,f,_⟩ := Rotor.aligned (L:=L) (R:=R) (d:=d) (i:=d+L+i)
    (x:=x) (y:=x) v (by intro _ _;rfl)
  have e := (activeAt (L:=L) (R:=R) (d:=d) x v).1
  obtain ⟨y,o,m,bound,h⟩ := g.lengthBound q u
  obtain ⟨k,after⟩ := remove (p.add (.more (Rotor.unmarked f) (.nil _))) h
    (Nat.le_trans e bound)
  refine ⟨_,c,y,k,p,?_,after,o⟩
  rw [g.value l,w] at f
  have z : Edge.phase d=Edge.phase 6 := Fin.ext (by simp only [Edge.phase,a])
  simpa only [Fires,address,symbol,z] using f

theorem readPhases (b : Bool) :
    (address 6 (binary b false)).val=375+15*b.toNat ∧
    (table.program.rules (address 6 (binary b false))).length=3384+846*b.toNat := by
  cases b <;> decide +kernel

end Rule30.Watched.Control.Seven.Edge.Anchor
