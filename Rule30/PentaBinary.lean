import Rule30.Penta

/-! A Penta digit is an absolute position of a high bit modulo five.
A sweep consumes precisely the old tape, so children of those highs
are all present in order before the first child can be consumed. -/
namespace Rule30.Penta.Binary
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
open ForwardLoom.Bobbin.Fifo (scan phase)

def block (r : Digit) : Word :=
  [decide (r=0),decide (r=1),decide (r=2),decide (r=3),decide (r=4)]

def encode (w : Tape) := w.flatMap block
def input (w : Tape) := encode w

def birth (P : Tape) (r : Digit) : Word :=
  [block 0,[true,false],block 0,[false],encode P][r.val]!

def source (P : Tape) : CTS.Program := ⟨5,by decide,birth P⟩

theorem singleton (p r : Digit) : scan p (block r)=⟨p,[p+r]⟩ := by
  decide +revert

theorem scan_encode (p : Digit) (w : Tape) : scan p (encode w)=⟨p,w.map (p+·)⟩ := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    rw [encode,List.flatMap_cons,scan.append,singleton]
    rw [encode] at ih
    simp only [ih,List.map_cons]
    rfl

theorem start (w : Tape) : scan 0 (input w)=⟨0,w⟩ := by
  rw [input,scan_encode]
  exact congrArg (ForwardLoom.Bobbin.Fifo.State.mk 0) (zeroProgram w)

theorem rule (P : Tape) (p r : Digit) : scan p (birth P r)=⟨next p r,put P p r⟩ := by
  have cases := (by decide : ∀i : Digit, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) r
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact (by decide : ∀q : Digit, scan q (block 0)=⟨q,[q]⟩) p
  · exact (by decide : ∀q : Digit, scan q [true,false]=⟨q+2,[q]⟩) p
  · exact (by decide : ∀q : Digit, scan q (block 0)=⟨q,[q]⟩) p
  · rfl
  · exact scan_encode p P

def children (P xs : Tape) := xs.flatMap (birth P)

theorem sent (P : Tape) (p : Digit) (xs : Tape) :
    scan p (children P xs)=send P p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons r xs ih =>
    rw [children,List.flatMap_cons,scan.append,rule,send]
    exact congrArg (pre (put P p r)) (ih _)

theorem sweep {P : Tape} {t : Nat} {w x y : Word} (h : line (source P) w t=x++y) :
    line (source P) w (t+x.length)=y++children P (scan (phase t) x).ones := by
  induction x generalizing y t with
  | nil => simpa [scan,children] using h
  | cons b x ih =>
    rw [List.length_cons,show t+(x.length+1)=t+1+x.length by omega,scan,←phase.add]
    have c : line (source P) w (t+1)=x++(if b then y++birth P (phase t) else y) := by
      rw [tick,h,show table (source P) t=birth P (phase t) from rfl]
      cases b <;> simp [takeOne,List.append_assoc]
    rw [ih c]
    cases b <;> simp [ForwardLoom.Bobbin.Fifo.pre,children,List.append_assoc]

def read (P : Tape) (w : Word) (t : Nat) := scan (phase t) (line (source P) w t)

theorem produced (P : Tape) (w : Word) (t : Nat) :
    line (source P) w (t+(line (source P) w t).length)=children P (read P w t).ones := by
  exact sweep (y:=[]) (List.append_nil _).symm

theorem generation (P : Tape) (w : Word) (t : Nat) :
    read P w (t+(line (source P) w t).length)=turn P (read P w t) := by
  rw [read,produced,sent,turn,read,scan.write]

def stamp (P : Tape) (w : Word) : Nat → Nat
  | 0 => 0
  | n+1 => stamp P w n+(line (source P) w (stamp P w n)).length

theorem exact (P : Tape) (w : Word) (n : Nat) :
    read P w (stamp P w n)=turns P (scan 0 w) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stamp,generation,ih,turns]

theorem blank (P : Tape) (w : Word) (n r : Nat) (a : line (source P) w n=[]) :
    line (source P) w (n+r)=[] := by
  induction r with
  | zero => exact a
  | succ r ih => rw [←Nat.add_assoc,tick,ih];rfl

/-- If the last sweep produced only zero bits, one more sweep consumes them. -/
theorem halt (P : Tape) (w : Word) :
    (∃t,line (source P) w t=[]) ↔ drains P (scan 0 w) := by
  constructor
  · rintro ⟨t,h⟩
    apply Classical.byContradiction
    intro no
    have live (i : Nat) : line (source P) w (stamp P w i)≠[] := by
      intro a
      apply no
      refine ⟨i,?_⟩
      rw [←exact,read,a]
      rfl
    have bound (i : Nat) : i≤stamp P w i := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        rw [stamp]
        have e := List.length_pos_iff.mpr (live i)
        omega
    have u := blank P w t (stamp P w t-t) h
    rw [Nat.add_sub_of_le (bound t)] at u
    exact live t u
  rintro ⟨n,h⟩
  refine ⟨stamp P w n+(line (source P) w (stamp P w n)).length,?_⟩
  have e := produced P w (stamp P w n)
  rw [exact,h] at e
  exact e

theorem correct (P w : Tape) :
    (∃t,line (source P) (input w) t=[]) ↔ drains P ⟨0,w⟩ := by
  rw [halt,start]

end Rule30.Penta.Binary
