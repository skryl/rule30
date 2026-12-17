import Rule30.TrackQuorumBankMarker

/-! Exact scope of the final-bit test. It detects an inconsistent
sample on the incoming wire. No other legal Queue word can agree
up to the survey and then diverge at the terminal tick. -/
namespace Rule30.TrackQuorum.Bank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackLyric.West
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def trace (p : CTS.Program) (w : Word) := sample ((Queue.code p).row w)
def sameUntil (p : CTS.Program) (w v : Word) (t : Nat) := ∀u,u<t → trace p w u=trace p v u

variable {p : CTS.Program} {w v : Word} {t : Nat}

theorem survey (h : sameUntil p w v (Station.deadline p w.length)) : w=v := by
  apply Classical.byContradiction
  intro z
  obtain ⟨a,u,b,rfl,rfl,e⟩ := TrackQuorum.split z
  obtain ⟨d,l,k,q⟩ := TrackQuorum.mark p a e
  let i := 3*a.length+d
  let j := 3*(a++u).length+2
  have b : i≤j := by unfold i j;rw [List.length_append];omega
  have c : Station.time p i<Station.deadline p (a++u).length := by
    rcases Nat.eq_or_lt_of_le b with y|y
    · rw [y];exact Station.sampled ..
    exact Nat.lt_trans (Station.order p y) (Station.sampled ..)
  have y := (Ruler.front q (Station.time p i)).1
  rw [Ruler.frame,Ruler.frame,(Station.timing p i).1] at y
  exact y (h _ c)

theorem installed (a : alarm p (trace p w) t) (h : sameUntil p w v t) : w=v := by
  obtain ⟨k,n,z,rfl,_⟩ := (aligned ..).mp a
  obtain rfl := (Probe.learned ..).mp z
  exact survey (fun i l => h i (by have := Probe.timely p w.length;omega))

theorem predictable (a : alarm p (trace p w) t) (h : sameUntil p w v t) :
    trace p v=trace p w := by
  rw [installed a h]

end Rule30.TrackQuorum.Bank
