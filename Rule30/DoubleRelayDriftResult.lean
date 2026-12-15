import Rule30.DoubleRelayDriftWrite

/-!
A single physical test has two legal instruction continuations, a
PC bit at +2 and an arithmetic result at +34. Every inserted head
within the live residual gap also leads to a full alternate transfer.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Drift
open Ruler

variable {x : Row} {r q s k : Nat}

def stopping (q : Nat) := if q=0 then 13 else 2
def cutRow (x : Row) (q : Nat) := Recurrent.toggle x (site 0 q)

theorem Flow.stopped (h : Flow x 0 q) :
    sim.Rel ⟨.spin,0,charge q⟩ (run x (stopping q)) := by
  cases q
  · exact Accepted.spin h.toZero.lock
  exact Accepted.spin (h.lock.many _)

theorem Flow.switch (h : Flow x (r+1) q) (p : turn q=true) :
    let z := cutRow x q
    (∀ j, z j≠x j ↔ j=site 0 q) ∧
    sim.Rel (bump r q) (run x 2) ∧ sim.Rel ⟨.spin,0,charge q⟩ (run z (stopping q)) ∧
    run x 2 (site 0 q+2)=false ∧ run z 2 (site 0 q+2)=true ∧
    raw (Contact.write (center x q))=(charge q+1)%4 ∧
    raw (Contact.write (center z q))=charge q%4 ∧
    low (center (run x 256) (q+1))=low (Contact.write (center x q)) ∧
    high (center (run x 256) (q+1))=high (Contact.write (center x q)) := by
  have u : Flow (cutRow x q) 0 q := h.shorten (by omega)
  have a := h.gate p false
  have b := h.gate p true
  rw [←revise] at b
  change frame (center x q) 2 20=false ∧ raw (Contact.write (center x q))=(charge q+1)%4 at a
  dsimp only at b
  rw [along,show (20:Int)+↑(2:Nat)+↑(span q)=site 0 q+2 by unfold site Split.line;omega] at a b
  exact ⟨Recurrent.toggle_one x _,Accepted.bump h p,u.stopped,a.1,b.1,a.2,b.2,h.reload p⟩

theorem Flow.rewrite (h : Flow x r q) (lt : s<r) (u : q+r≤k) (v : 512*r≤k) :
    let z := Recurrent.toggle x (site s q)
    let w := run z (span s)
    sim.Rel (test s q) z ∧ inspect z k=test s q ∧
    sim.Rel (test 0 (q+s)) w ∧ inspect w k=test 0 (q+s) ∧
    raw (center w (q+s))=charge (q+s)%4 ∧
    sim.Rel ⟨.spin,0,charge (q+s)⟩ (run w (stopping (q+s))) := by
  have g := h.shorten lt
  have a := g.after s (by omega)
  rw [Nat.sub_self] at a
  exact ⟨g.tested,g.read (by omega) (by omega),a.tested,a.read (by omega) (by omega),
    a.code.2,a.stopped⟩

theorem result (r y k : Nat) (ok : y≤r) (u : r≤k) :
    let n := r-y
    let z := run (Split.seed r y) (512*y+span n)
    sim.Rel (test 0 n) z ∧ inspect z k=test 0 n ∧
    raw (center z n)=charge n%4 ∧
    sim.Rel ⟨.spin,0,charge n⟩ (run z (stopping n)) ∧
    ¬Split.alarm.eventually (Split.seed r y) := by
  have h := live r y (r-y) (by omega)
  rw [Nat.sub_self] at h
  exact ⟨h.tested,h.read (by omega) (by omega),h.code.2,h.stopped,
    fun g => Nat.not_lt.mpr ok ((Split.compare _ _).mp g)⟩

theorem difference (m y q : Nat) (ne : 0<m) (p : turn q=true) :
    let z := run (Split.seed (y+q+2*m) y) (512*y+span q)
    let w := run z (span (2*m))
    let v := cutRow z q
    sim.Rel (bump (2*m-1) q) (run z 2) ∧
    sim.Rel ⟨.spin,0,charge q⟩ (run v (stopping q)) ∧
    sim.Rel ⟨.spin,0,charge q+m⟩ (run w (stopping (q+2*m))) ∧
    raw (Contact.write (center z q))=(charge q+1)%4 ∧
    raw (Contact.write (center v q))=charge q%4 := by
  have h := live (y+q+2*m) y q (by omega)
  rw [show y+q+2*m-y-q=2*m-1+1 by omega] at h
  have g := h.after (2*m) (by omega)
  rw [show 2*m-1+1-2*m=0 by omega] at g
  have a := g.stopped
  rw [show charge (q+2*m)=charge q+m by unfold charge;omega] at a
  obtain ⟨_,b,c,_,_,d,e,_⟩ := h.switch p
  exact ⟨b,c,a,d,e⟩

theorem install (w : List Bool) :
    sim.Rel (start (w.count true) (w.count false)) (Split.encoder.row w) := by
  rw [Split.row]
  exact initial _ _

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Drift
