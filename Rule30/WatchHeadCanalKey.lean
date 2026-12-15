import Rule30.WatchHeadCanalEdit

/-! A local single-cell gate. An arbitrary upper half-row can be
present on either branch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet

private def initial : Stage := ⟨12,0x954,[42]⟩

private def path : List Stage :=
  [⟨12,0xf56,[42]⟩,
   ⟨12,0x152,[42]⟩,
   ⟨12,0x35e,[43]⟩,
   ⟨12,0xd43,[41]⟩,
   ⟨12,0x564,[46]⟩,
   ⟨12,0xd3e,[35]⟩,
   ⟨12,0x5c2,[52]⟩,
   ⟨12,0xc66,[22]⟩,
   ⟨12,0x6ba,[18,50]⟩,
   ⟨12,0xa8a,[31,63]⟩,
   ⟨12,0xadb,[0,32]⟩]

private theorem computed : check 0 initial path=true := by decide +kernel

variable {x : Row} {b : Int}

theorem openKey (l : Lower x b 0) (q : Has x (b+1) 18 0x2a954) (n : Nat) :
    First x (b-41*↑n) (11+129*n) ∧ Pulse (run x (11+129*n)) (b-41*↑n) := by
  have a := verified l (show initial.holds x b from ⟨42,by decide,q⟩) computed
  exact deliver a.1 ⟨a.1.2.phase (by decide),a.2⟩ n

theorem closedKey (l : Lower x b 0) (q : Has x (b+1) 18 0x2a95c) : Off x b := by
  apply Locked.forever (t:=0)
  exact ⟨l,348,by decide,q.replace (by decide) (by decide)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
