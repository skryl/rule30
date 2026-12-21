import Rule30.GridRevisitMajorityHigherShiftWordRoute

/-!
The first set digit is also the first nonzero raw memory cell at
contact. Only the remaining cells can be altered by the rest of
the word or program. A single generated failure bit is the trigger
of the three-cell arithmetic and the flag sent down the track.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Word
open Diagonal (Tape)
open Triple (Track odd)
set_option maxHeartbeats 1400000
set_option Elab.async false

def pairs (r : Nat) (u : List Bool) := span r+age u
def ray (r : Nat) (u : List Bool) := 2*pairs r u+1

variable {x : Row} {p : Int} {a : Bool} {u w : List Bool} {f : Tape} {r k : Nat}

private theorem clear (d : found u=false) (w : List Bool) (f : Tape) :
    stream (u++w) f=series (age u) (stream w f) := by
  induction u with
  | nil => funext i;simp [age,series]
  | cons c u ih =>
    have t : c=false ∧ found u=false := by simpa [found] using d
    funext i
    rw [age,List.length_cons,show 2*(u.length+1)=age u+2 by unfold age;omega,
      List.cons_append,t.1]
    match i with
    | 0 => rw [series,if_pos (by omega)];rfl
    | 1 => rw [series,if_pos (by omega)];rfl
    | i+2 =>
      rw [stream,ih t.2,series,series]
      split <;> split <;> first | rfl | omega | (congr 1;omega)

theorem gap (r : Nat) (d : found u=false) (w : List Bool) (f : Tape)
    (l : k<2*pairs r u) : image r (u++w) f k=false := by
  have z : series (span r) (series (age u) (stream w f))=series (pairs r u) (stream w f) := by
    funext i
    simp only [series,pairs]
    split
    · rw [if_pos (by omega)]
    split <;> split <;> first | rfl | omega | (congr 1;omega)
  rw [image,stage,clear d,z]
  exact blank _ _ l

private theorem atGap (h : Entry x p false (image r (u++a::w) f)) (d : found u=false) :
    let k := 2*pairs r u
    Track x p k true (behind x p k) (behind x p (k+1)) (behind x p (k+2)) := by
  refine ⟨h.lead,h.side,h.pair,?_,rfl,?_,?_⟩
  · intro i l
    change behind x p i=false
    rw [h.stored]
    exact gap _ d _ _ l
  all_goals dsimp only [behind];congr 1;omega

theorem contact (h : Entry x p false (image r (u++a::w) f)) (d : found u=false) :
    behind x p (2*pairs r u)=false ∧ behind x p (ray r u)=a := by
  have z := (atGap h d).operation
  have g := (start h).digit.2.2
  dsimp only at z g
  have o : odd (pairs r u)=true := by unfold odd pairs age span;simp
  rw [show 2*pairs r u/2=pairs r u by omega,show odd (2*pairs r u)=false by simp [odd],o,
    Triple.left,Triple.right] at z
  rw [show offset r u+1=pairs r u+2 by unfold offset beginAt pairs;omega,
    show p+2-↑(pairs r u+2:Nat)=p-↑(pairs r u) by omega,emits,d,
    Prod.mk.injEq] at g
  have e := z.2.1.symm.trans g.2
  have q := z.1.symm.trans g.1
  simpa [ray] using And.intro e q

theorem firstCell (h : Entry x p false (image r (u++true::w) f)) (d : found u=false) :
    (∀i<ray r u,behind x p i=false) ∧ behind x p (ray r u)=true := by
  refine ⟨?_,(contact h d).2⟩
  intro i e
  by_cases l : i<2*pairs r u
  · rw [h.stored]
    exact gap _ d _ _ l
  rw [show i=2*pairs r u by unfold ray at e;omega]
  exact (contact h d).1

theorem track (h : Entry x p false (image r (u++true::w) f)) (d : found u=false) :
    Track x p (ray r u) true true (behind x p (ray r u+1)) (behind x p (ray r u+2)) := by
  obtain ⟨a,b⟩ := firstCell h d
  refine ⟨h.lead,h.side,h.pair,a,b,?_,?_⟩
  all_goals rw [behind];congr 1;omega

theorem trigger (h : Entry x p false (image r (u++true::w) f)) (d : found u=false) :
    let t := offset r u+1
    let j := p+2-↑t
    let y := run x t
    (y j,y (j+1))=(true,false) ∧ step (Triple.put y j false) (j+1)=(!step y (j+1)) ∧
      run (Triple.put y j false) 2 j=(!run y 2 j) := by
  have z := (track h d).restore (by unfold ray;omega)
  have f := (start h).digit.2.2
  dsimp only at *
  rw [emits,d] at f
  rw [show ray r u/2=pairs r u by unfold ray;omega,show odd (ray r u)=true by
      simp [odd,ray,Nat.add_mod],Triple.station,Triple.signal,if_pos rfl,if_pos rfl] at z
  rw [show offset r u+1=pairs r u+2 by unfold offset beginAt pairs;omega,
    show p+2-↑(pairs r u+2:Nat)=p-↑(pairs r u) by omega] at f ⊢
  exact ⟨f,z.2⟩

end Rule30.Grid.Revisit.Majority.Higher.Shift.Word
