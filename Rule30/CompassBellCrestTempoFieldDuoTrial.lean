import Rule30.CompassBellCrestTempoFieldDuoFacts

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duo
open Rule30.HiddenTile.Difference.Pivot.Five.Stock (flip)

def mark (x : Row) (j : Int) (e : Bool) : Row := if e then flip x j else x
def firstCell := place 6+1
def secondCell := place 1+1
def firstWrite (x : Row) (e : Bool) := mark (run x 112) firstCell e
def secondWrite (x : Row) (e f : Bool) := mark (run (firstWrite x e) 40) secondCell f

variable {x : Row} {v k : Nat} {a b : Bool}

theorem State.mark (s : State x k v) (e : Bool) :
    State (Duo.mark x (place k+1) e) k (put v e) := by
  cases e
  · exact s
  exact s.alter 1

theorem chain (s : State x 19 v) (e f : Bool) :
    let y := mark (run x 104) firstCell e
    let z := mark (run y 40) secondCell f
    State (run x 96) 7 (prior v) ∧ State (run x 104) 6 (one v) ∧
    State (run y 32) 2 (again v e) ∧ State (run y 40) 1 (two v e) ∧
    State (run z 8) 0 (finish v e f) := by
  have p : State (run x 96) 7 (prior v) := State.after (k:=7) 12 s
  have q := p.next
  rw [←run_add] at q
  have r := q.mark e
  have u := State.after (k:=2) 4 r
  have w := u.next
  rw [←run_add] at w
  exact ⟨p,q,u,w,(w.mark f).next⟩

def System (x : Row) (a b : Bool) := State x 20 (bits a b)

theorem System.trial (s : System x a b) (e f : Bool) :
    let y := firstWrite x e
    let z := secondWrite x e f
    State (run x 104) 7 (prior (advance (bits a b))) ∧
    State (run x 112) 6 (one (advance (bits a b))) ∧
    State (run y 32) 2 (again (advance (bits a b)) e) ∧
    State (run y 40) 1 (two (advance (bits a b)) e) ∧
    State (run z 8) 0 (finish (advance (bits a b)) e f) := by
  have h := chain (State.next s) e f
  dsimp only at h
  rw [←run_add,←run_add] at h
  exact h

theorem System.first (s : System x a b) :
    run x 112 firstCell=a ∧ run x 111 (firstCell-1)=(!a) ∧
    Rule30.step (flip (run x 111) (firstCell-1))=firstWrite x true := by
  obtain ⟨u,g,_⟩ := verified a b false false
  obtain ⟨p,q,_⟩ := s.trial false false
  have h := p.pulse u
  dsimp only at h
  rw [←g]
  rw [←run_add,←run_add,show place (6+1)=firstCell by unfold firstCell place;omega] at h
  exact ⟨q.control,h⟩

theorem System.second (s : System x a b) (e : Bool) :
    let y := firstWrite x e
    run y 40 secondCell=nextBit a b e ∧ run y 39 (secondCell-1)=(!nextBit a b e) ∧
      Rule30.step (flip (run y 39) (secondCell-1))=secondWrite x e true := by
  obtain ⟨_,_,u,g,_⟩ := verified a b e false
  obtain ⟨_,_,p,q,_⟩ := s.trial e false
  have h := p.pulse u
  dsimp only at h
  rw [←run_add,←run_add,show place (1+1)=secondCell by unfold secondCell place;omega] at h
  have r : run (firstWrite x e) 40 secondCell=nextBit a b e := q.control.trans g
  exact ⟨r,h.1.trans (congrArg Bool.not g),h.2⟩

theorem System.exit (s : System x a b) (e f : Bool) :
    let z := secondWrite x e f
    Key.Open (run z 8) station true ∧ run z 8 lastBit=answer a b e f := by
  obtain ⟨_,_,_,_,l,u⟩ := verified a b e f
  obtain ⟨h,g⟩ := (s.trial e f).2.2.2.2.finish l
  exact ⟨h,g.trans u⟩

theorem System.verdict (s : System x a b) (e f : Bool) :
    rings (secondWrite x e f) ↔ answer a b e f=true := by
  obtain ⟨h,g⟩ := s.exit e f
  rw [Key.exact (beginsAt h (by decide)) h,←show lastBit=Key.tap station from rfl,g]

theorem System.opens (s : System x a b) :
    Key.Open (run x 160) station true ∧ run x 160 lastBit=(a||b) := by
  rw [show 160=112+40+8 by decide,run_add,run_add]
  exact s.exit false false

theorem System.answer (s : System x a b) : rings x ↔ (a||b)=true := by
  obtain ⟨h,g⟩ := s.opens
  rw [Key.exact (beginsAt h (by decide)) h,←show lastBit=Key.tap station from rfl,g]

theorem System.time (s : System x a b) (m : (a||b)=true) : Flare.first x 33755 := by
  obtain ⟨h,g⟩ := s.opens
  rw [show 33755=160+3+26*(station+2) by decide]
  apply Key.sent (beginsAt h (by decide)) h
  exact g.trans m

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duo
