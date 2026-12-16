import Rule30.CyclicScanVoteAssign

/-! Reassign any of the three actual cells on the first vote row.
The conditional terminal queue and all-time alarm then use the new
inputs. A change cannot have reached the receiver before the last vote. -/
namespace Rule30.CyclicScan.Vote
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def trial (x : Row) (s : Nat) (j : Int) (q : Pins) (f : Bool) :=
  Meter.splice (run x) s (assign (run x s) j q f)

variable {x : Row} {s n : Nat} {p : Pins} {cs : List Pins} {b e : Bool}

theorem Ready.trial (h : Ready (run x s) (east n (p::cs)) (plate n b (p::cs)) e)
    (u : CyclicScan.Canal.Room (done s (p::cs)) n) (l : 2≤n) (q : Pins) (f : Bool) :
    let y := Vote.trial x s (east n (p::cs)) q f
    let t := done s (p::cs)
    Choice.Bridge y t n b ∧ y t (Choice.portAt n)=fold (q::cs) f := by
  have base := h.bridge u l
  let j := east n (p::cs)
  let z := assign (run x s) j q f
  let y := Vote.trial x s j q f
  let t := done s (p::cs)
  have a : Ready z (east n (q::cs)) (plate n b (q::cs)) f := by
    unfold plate at h ⊢
    rw [prepare] at h ⊢
    exact h.reassign q f
  have atVote : Ready (y t) (Choice.portAt n) (Choice.target n b) (fold (q::cs) f) := by
    have g := a.arrive (x:=z) (s:=0)
    rw [done,Nat.zero_add] at g
    unfold y t Vote.trial done
    rw [Meter.splice.right]
    exact g
  refine ⟨⟨u,l,?_,atVote.face,?_⟩,atVote.2.2⟩
  · intro i hi
    by_cases r : i<s
    · dsimp only [Vote.trial]
      rw [Meter.splice.left r]
      exact base.past i hi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt r)
    intro m
    have w := base.past (s+k) hi m
    rw [run_add] at w
    dsimp only [Vote.trial]
    rw [Meter.splice.right,←w]
    apply light_cone
    intro i _ h1
    apply assign.outside
    unfold east Choice.portAt CyclicScan.Canal.contact CyclicScan.Canal.base
    unfold done at hi
    omega
  intro i
  dsimp only [Vote.trial,done]
  rw [Nat.add_assoc,Meter.splice.right,Meter.splice.right,run_add]

theorem Ready.verdict (h : Ready (run x s) (east n (p::cs)) (plate n b (p::cs)) e)
    (u : CyclicScan.Canal.Room (done s (p::cs)) n) (l : 2≤n) (q : Pins) (f : Bool) :
    let y := Vote.trial x s (east n (p::cs)) q f
    let t := done s (p::cs)
    let fire := b=true ∨ fold (q::cs) f=false
    ((∃ i, Meter.alarm y i) ↔ fire) ∧
    (∀ i, CyclicScan.Canal.first y i ↔ fire ∧ i=26*Choice.cycles t n b+73) := by
  obtain ⟨a,e⟩ := h.trial u l q f
  dsimp only
  have g : Choice.call (Vote.trial x s (east n (p::cs)) q f) (done s (p::cs)) n ↔
      b=true ∨ fold (q::cs) f=false := by
    rw [Choice.call,Choice.offset,a.face.real,e]
  exact ⟨a.detect.trans g,fun i => by rw [a.first,g]⟩

end Rule30.CyclicScan.Vote
