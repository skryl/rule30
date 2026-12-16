import Rule30.PentaSlantInk
import Rule30.HiddenTileSirenCode

/-! The unpadded source uses two physical comparisons. Adding the
same known number of active frames at the end of each field lets a
single pulse suffice. All free bits then occupy disjoint slots. -/
namespace Rule30.Penta.Slant
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def jobs (u v : Word) : List Curtain.Query :=
  [⟨u++v.map (!·),v.length⟩,⟨v++v++u.map (!·),u.length+1⟩]

theorem queried (u v : Word) :
    (∃ q∈jobs u v,q.reports) ↔ drains (input u v) := by
  have h := Curtain.counts u
  have f := Curtain.counts v
  rw [compare]
  simp [jobs,Curtain.Query.reports]
  omega

def direct (u v : Word) := (Siren.code (fun _ => jobs u v)).row []

theorem full (u v : Word) :
    Curtain.detector.eventually (direct u v) ↔ drains (input u v) :=
  (Siren.correct _ _).trans (queried u v)

theorem quietFull (u v : Word) (h : Returns (input u v)) :
    (∀t,¬Curtain.detector.fires (run (direct u v) t)) ∧
      ∀t,Siren.duration (jobs u v)≤t →
        (Balance.detector.fires (run (direct u v) t) ↔ t%14=12) :=
  Siren.falseAlarms (fun _ => jobs u v) [] (fun q m r => forever h ((queried u v).mp ⟨q,m,r⟩))

def lead (n : Nat) := List.replicate ((n+199)/200) false
def bits (l r : Word) := lead (l.length+r.length)++(l++r.map (!·))
def device (l r : Word) := (Balance.code r.length).row (bits l r)
def pad (n : Nat) (w : Word) := w++List.replicate (n+1) true
def word (u v : Word) := input (pad u.length u) (pad u.length v)
def row (u v : Word) := device (pad u.length u) (pad u.length v)

theorem short (w : Word) : w.count true≤w.length := by
  have h := Curtain.counts w;omega

theorem total (l r : Word) :
    (bits l r).count true + r.count true = l.count true + r.length := by
  have h := Curtain.counts r
  rw [bits,List.count_append,List.count_append,h.2]
  simp [lead,List.count_replicate];omega

theorem onePulse (l r : Word) :
    Balance.detector.eventually (device l r) ↔ l.count true<r.count true := by
  rw [device,Balance.correct]
  have h := total l r;omega

theorem score (n : Nat) (u : Word) : (pad n u).count true=u.count true+n+1 := by
  simp [pad,List.count_append];omega

theorem padded (u v : Word) : drains (word u v) ↔ u.count true<v.count true := by
  rw [word,compare,score,score]
  have h := short u;omega

theorem fixed (u v : Word) :
    Balance.detector.eventually (row u v) ↔ drains (word u v) := by
  rw [row,onePulse,score,score,padded];omega

theorem repeated (u v : Word) :
    ¬Balance.detector.eventually (row u v) ↔ Returns (word u v) := by
  rw [fixed,padded,word,survives,score,score]
  have h := short u;omega

theorem firstHit (u v : Word) (t : Nat) :
    Balance.firstAt (row u v) t ↔
      drains (word u v) ∧ t=Balance.arrival (bits (pad u.length u) (pad u.length v)) := by
  rw [←fixed,row,device,Balance.reading,Balance.correct]

theorem still (u v : Word) (l : ¬ drains (word u v)) :
    let a := pad u.length u
    let b := pad u.length v
    ∀t i,i≤ -7 → run (row u v) (Balance.time b.length (bits a b).length+t) i=decide (i%2=1) := by
  have e := mt (fixed u v).mp l
  rw [row,device,Balance.correct] at e
  rw [row,device,Balance.encoded]
  exact Balance.stripe (Nat.le_of_not_gt e)

end Rule30.Penta.Slant
