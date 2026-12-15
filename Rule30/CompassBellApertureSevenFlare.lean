import Rule30.CompassBellApertureSevenFlareFrame

namespace Rule30.Watched.Control.Seven.Edge.Flare
open Well (scanner)
open Quay (line)
open Scan (binary bit)

/-- Contents of an actual binary frame, including the flag which
selects the following physical clock bit on this same orbit. -/
theorem delivered {m t i : Nat} {b : Bool} (h : Frame m b t i) :
    let d := Fuse.due m
    ∃ k r n p x,
      let y := line (track m b) r p t x
      6≤n ∧ Well.Blank n x ∧
      trace m b i=(scanner machine).state 0 (Well.board k (r+d+1+n) (Quay.phase t) y) ∧
      (∀ j<d,y (r+j)=binary (b && decide (j≤t)) true) ∧
      y (r+d)=binary (row m b t 0) true ∧
      (∀ j,bit (y (r+d+1+j))=row m b t (1+↑j)) ∧
      driver.issue (Quay.phase t) (bit (y (r+(d-1))))=row m b (t+1) 0 ∧
      Well.result machine (Quay.phase t) y (r+d+1)=
        [Well.datum (Quay.phase (t+1)) (binary (row m b (t+1) 0) true)] := by
  obtain ⟨x,q,k,r,n,p,_,l,_,w,f⟩ := h
  refine ⟨k,r,n,p,x,l,w,f,fun j u => flags _ _ _ _ _ _ _ u,?_,?_,?_,?_⟩
  · rw [show row m b t 0=(track m b).pulse t from (onClock m b t).1]
    exact Quay.atClock _ _ _ _ _
  · intro j
    change bit (line (track m b) r p t x (r+(track m b).width+1+j))=_
    rw [Quay.atData,Quay.info,(Scan.read _ _).1,q]
  · have e := (track m b).positive
    change driver.issue _ (bit (line (track m b) r p t x (r+((track m b).width-1))))=_
    rw [Quay.atMask _ _ _ _ _ _ (by omega),
      show (track m b).width-((track m b).width-1)=1 by omega,
      (Scan.read _ _).1,Quay.flag,(track m b).issue]
    exact (onClock m b _).1.symm
  rw [show row m b (t+1) 0=(track m b).pulse (t+1) from (onClock m b _).1]
  exact Quay.send _ _ _ _ _ _

/-- At physical time d the true and false rows differ
at exactly one site. Before the arrival they agree strictly
east of the approaching command. -/
theorem arrival (m : Nat) :
    let d := Fuse.due m
    row m true d=flip (row m false d) 0 ∧
      ∀ t≤d,∀ i : Int, -↑d+↑t<i → row m true t i=row m false t i := by
  dsimp only [row]
  rw [Fuse.original,(Fuse.fit m true).1]
  exact ⟨rfl,(Fuse.fit m true).2⟩

end Rule30.Watched.Control.Seven.Edge.Flare
