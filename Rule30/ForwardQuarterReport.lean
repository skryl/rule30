import Rule30.ForwardQuarterStage

/-!
Within two more ticks every written bit acts on a higher record.
Choose the first neighbor when the lower guard is zero, otherwise
the second. An edit of the written bit reverses that observation
and the next load. No preservation of the other neighbor is needed.
-/
namespace Rule30.ForwardQuarter
open RingScan
open ForwardWall (flipSite Through earlier)

def dest (x : Tape) (u : Nat) := if x (u-1) then u+2 else u+1
def wait (x : Tape) (u : Nat) := if x (u-1) && x (u+1) then 2 else 1

variable {x y : Tape} {p r u b k : Nat} {d : Dates}

theorem read (x : Tape) (h : 2≤u) :
    let v := dest x u
    let t := wait x u
    (v=u+1 ∨ v=u+2) ∧ (t=1 ∨ t=2) ∧ steps x t v=(x v ^^ x u) := by
  obtain ⟨n,e⟩ : ∃ n, u=n+2 := ⟨u-2,by omega⟩
  subst u
  dsimp only [dest,wait]
  rw [show n+2-1=n+1 by omega]
  cases g : x (n+1) <;> cases w : x (n+2+1) <;>
    simp [steps,push,g,w] <;> cases a : x (n+2) <;> simp_all

theorem edited (x : Tape) (h : 2≤u) :
    let v := dest x u
    let t := wait x u
    let z := flipSite x u
    dest z u=v ∧ wait z u=t ∧ steps z t v=(!steps x t v) ∧
    ∀ n, steps z n u=(!steps x n u) := by
  let z := flipSite x u
  have p : dest z u=dest x u := by simp [z,dest,flipSite,show u-1≠u by omega]
  have q : wait z u=wait x u := by simp [z,wait,flipSite,show u-1≠u by omega]
  have s : z (dest x u)=x (dest x u) := by
    have := (read x h).1
    exact if_neg (by omega)
  have k : z u=(!x u) := by simp [z,flipSite]
  have a : ForwardCarry.Difference z x ⟨u-1⟩ :=
    ⟨earlier x (show u-1<u by omega),by
      rw [ForwardCarry.Gate.site,show u-1+1=u by omega,k]⟩
  have t := (read z h).2.2
  rw [p,q,s,k,Bool.xor_not,←(read x h).2.2] at t
  refine ⟨p,q,t,?_⟩
  intro n
  have c := (a.time n).bit
  rwa [ForwardCarry.Gate.site,show u-1+1=u by omega] at c

theorem Stage.readback (h : Stage x p r u b d) (e : 3<p) :
    let z := steps x d.finish
    let y := flipSite z u
    let v := dest z u
    let n := wait z u
    let gap := d.load+p-d.finish
    steps z n v=(z v ^^ written x u d) ∧
    steps y n v=(!steps z n v) ∧
    steps z gap u=loaded (steps x p) u d ∧
    steps y gap u=(!loaded (steps x p) u d) := by
  let z := steps x d.finish
  have f : 2≤u := Nat.le_trans (by decide) h.target.room
  have a := edited z f
  have := h.burst.duration
  have c : steps z (d.load+p-d.finish) u=loaded (steps x p) u d := by
    rw [loaded,commute x p d.load]
    unfold z
    rw [←steps_add,Nat.add_sub_of_le (by omega),steps_add]
  refine ⟨(read z f).2.2,a.2.2.1,c,?_⟩
  rw [←c]
  exact a.2.2.2 _

theorem delta (a : Through y x (u-1)) (e : 0<u) (n : Nat) :
    steps y n u=(y u ^^ (x u ^^ steps x n u)) := by
  have w := ForwardCarry.difference_xor (g:=⟨u-1⟩) a n
  rwa [ForwardCarry.Gate.site,show u-1+1=u by omega] at w

theorem Stage.arbitrary (h : Stage x p r u b d)
    (a : Through y (steps x d.load) (u-1)) :
    steps y (d.finish-d.load) u=(y u ^^ issue x u d) ∧
    steps y p u=steps y (d.finish-d.load) u := by
  have e := h.burst.order
  have f : 0<u := Nat.lt_of_lt_of_le (by decide) h.target.room
  rw [delta a f,delta a f p,←steps_add x d.load (d.finish-d.load),
    Nat.add_sub_of_le (by omega),commute x d.load p,←h.burst.next]
  exact ⟨rfl,rfl⟩

theorem Stage.continues (h : Stage x p r u b d)
    (a : Through y (steps x d.load) (u-1)) (k : Nat) :
    let z := visit y p k
    let w := steps z (d.finish-d.load)
    w u=(z u ^^ issue (visit x p k) u d) ∧ visit y p (k+1) u=w u := by
  have g : Through (visit y p k) (steps (visit x p k) d.load) (u-1) := by
    unfold visit
    rw [commute x]
    exact a.time _
  rw [visit_next]
  exact (h.repeat k).arbitrary g

def replace (x y : Tape) (p r u : Nat) (d : Dates) : Tape := fun j =>
  if r≤j ∧ j<u then steps (steps x p) d.load j else y j

/-- Swap the encoded lower phase at the load. Its band can contain
several rays. The first local input of the write reverses while
the prior target and every higher ray stay at their actual values.
Both sides have the full uninterrupted return law. -/
theorem Stage.switch (h : Stage x p r u b d)
    (a : Through y (steps x d.load) (u-1)) :
    let z := replace x y p r u d
    (∀ j, j<r ∨ u≤j → z j=y j) ∧ z r=(!y r) ∧
    Through z (steps (steps x p) d.load) (u-1) ∧
    steps z (d.finish-d.load) u=(!steps y (d.finish-d.load) u) ∧
    steps z p u=(!steps y p u) := by
  let z := replace x y p r u d
  have l := h.source.next h.target
  have c (j : Nat) (e : j<r ∨ u≤j) : z j=y j := by
    rw [show z=replace x y p r u d from rfl,replace,if_neg (by omega)]
  have e : Through z (steps (steps x p) d.load) (u-1) := by
    intro j v
    by_cases m : j<r
    · rw [c _ (.inl m),a _ v,h.source.low _ m]
    rw [show z=replace x y p r u d from rfl,replace,if_pos (by omega)]
  have s : z r=(!y r) := by
    rw [e _ (by omega),h.source.flip,a _ (by omega)]
  have i := h.arbitrary a
  have j := h.rotate.arbitrary e
  have k : steps z (d.finish-d.load) u=(!steps y (d.finish-d.load) u) := by
    rw [j.1,i.1,c _ (.inr (Nat.le_refl _)),h.alternate,Bool.xor_not]
  exact ⟨c,s,e,k,by rw [j.2,i.2,k]⟩

end Rule30.ForwardQuarter
