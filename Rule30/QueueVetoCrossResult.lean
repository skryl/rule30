import Rule30.QueueVetoCrossFuture
import Rule30.QueueVetoClashResult

/-! On a positive Clash instance the single crossing edit vetoes
the alarm and the authentic command ranks, through the first empty
tape. These comparisons use the dates of the unedited simulation. -/
namespace Rule30.QueueVeto.Clash
open Compare (Pairs same Board)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin (X Y)
open ForwardLoom.Bobbin.Fifo (State Digit Tape scan children send phase sweep printed load turn turns)
open ForwardLoom.Bobbin.Fifo.Clash (nums chunk tags)
open Rotor.Front.Pair.Compass.Queue.Binary (age body)
open Bobbin (program)
set_option maxRecDepth 8192
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Binary (parse)
open Queue.Flare.Focus.Path (live)

namespace Cut
variable (ps : Pairs) (k : Nat)

theorem liveBefore {i : Nat} (l : i≤finish ps.length) : live program (input ps) i := by
  intro j h e
  have u := ((exactEnd ps j).mp e).2
  omega

theorem fits (g : Stops ps) (l : k≤541199) :
    let b := board ps k
    b.visit≤Board.commandAt (input ps) (b.index+1) := by
  have u := (matchesAt ps k).interval.2.2.2
  have v := inTime ps k g l
  change (board ps k).visit≤Board.commandAt (input ps) (index ps.length+1)
  omega

theorem observed (g : Stops ps) :
    let b := board ps k
    let w := input ps
    Watched.Control.First (row ps k) b.due ∧
    (∀ t, ¬Watched.alarm.fires (b.veto t)) ∧
    (∀ t,b.visit≤t → ∀ m j u,
      (b.Delayed w m (b.view (run (row ps k)) t) t j u ↔ j=b.index ∧ u.headD true=true) ∧
      (b.Delayed w m (b.view b.veto t) t j u ↔ j=b.index ∧ u.headD true=false)) := by
  rw [encoded]
  exact (matchesAt ps k).paired ((halts ps).mp g)

theorem disrupted (g : Stops ps) (l : k≤541199) {i : Nat}
    (a : index ps.length<i) (d : i≤finish ps.length) :
    let b := board ps k
    let w := input ps
    let t := Board.commandAt w i
    (∀j u,parse (b.clock w) (Queue.Fast.raw program).length
      (b.view (run (row ps k)) t) j u=true ↔ i=j ∧ u=(current ps i).tape) ∧
    (∀m v,¬parse (b.clock w) m (b.view b.veto t) i v=true) := by
  rw [encoded]
  exact ⟨(board ps k).authentic (liveBefore ps d),
    (board ps k).invalid (fits ps k g l) a (liveBefore ps d)⟩

theorem exhausted (g : Stops ps) (l : k≤541199) :
    let b := board ps k
    let w := input ps
    let i := finish ps.length
    let t := Board.commandAt w i
    (∀j u,parse (b.clock w) (Queue.Fast.raw program).length
      (b.view (run (row ps k)) t) j u=true ↔ i=j ∧ u=[]) ∧
    (∀m v,¬parse (b.clock w) m (b.view b.veto t) i v=true) ∧
    (∀m j v,parse (b.clock w) m (b.view b.veto t) j v=true → j=b.index+1) := by
  have l' : index ps.length+1<finish ps.length := by rw [growth,finish];omega
  have d := disrupted ps k g l (by omega) (Nat.le_refl _)
  have q := (exactEnd ps (finish ps.length)).mpr ⟨(halts ps).mp g,Nat.le_refl _⟩
  dsimp only at d ⊢
  rw [q] at d
  exact ⟨d.1,d.2,fun _ _ _ p =>
    (board ps k).aliasRank (fits ps k g l) l' (liveBefore ps (Nat.le_refl _)) p⟩

end Cut
end Rule30.QueueVeto.Clash
