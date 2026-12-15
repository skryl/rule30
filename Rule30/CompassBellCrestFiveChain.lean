import Rule30.CompassBellCrestFiveFormula

namespace Rule30.HiddenTile.Difference.Pivot.Five
open Restart (Past Bits)
open Port (port dock contact center extent)

def margin (k : Nat) := 15*k+80
def duration (k : Nat) := 13*k
def origin (n k : Nat) := port n+6*↑k

def chain (n : Nat) : Bits → Row
  | [] => dock false true n
  | b::bs => paint (origin n (b::bs).length) b (chain n bs)

def State (x : Row) (n : Nat) (q : Q) (bs : Bits) :=
  Strip x (origin n bs.length) 5 (word q) ∧ ∀i<origin n bs.length,x i=chain n bs i

variable {x : Row} {n : Nat} {q : Q} {b : Bool} {bs : Bits}

theorem State.ready (p : State x n q (b::bs)) :
    Prepared x (origin n (b::bs).length) q b (chain n bs) := p

theorem State.next (p : State x n q (b::bs)) :
    State (run x 13) n (move b q) bs := by
  have h := p.ready.next
  rw [show origin n (b::bs).length-6=origin n bs.length by
    unfold origin;rw [List.length_cons];omega] at h
  exact h

theorem across (as : Bits) (p : State x n q (as++bs)) :
    State (run x (duration as.length)) n (execute q as) bs := by
  induction as generalizing x q with
  | nil => exact p
  | cons b as ih =>
    rw [List.cons_append] at p
    rw [execute,show duration (b::as).length=13+duration as.length by
      unfold duration;rw [List.length_cons];omega,run_add]
    exact ih p.next

def put (x : Row) (j : Int) (q : Q) : Row := fun i =>
  if j≤i ∧ i<j+5 then (word q).testBit (i-j).toNat else x i

theorem State.replace (p : State x n q bs) (v : Q) :
    State (put x (origin n bs.length) v) n v bs := by
  constructor
  · intro i hi
    rw [put,if_pos (by omega),show (origin n bs.length+↑i-origin n bs.length).toNat=i by omega]
  intro i hi
  rw [put,if_neg (by omega),p.2 _ hi]

theorem State.finish (p : State x n q bs) :
    Port.Final (run x (duration bs.length+69)) false true n (bit (execute q bs)) := by
  have f := across (bs:=[]) bs (by rw [List.append_nil];exact p : State x n q (bs++[]))
  rw [State,show origin n ([] : Bits).length=port n by simp [origin],chain] at f
  have s := f.1 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at s
  rw [run_add,bit,←s]
  exact Port.docked f.2

theorem fixed (s : Bool) :
    answer false true s=s ∧ (s=true → due false true s false=20) := by cases s <;> decide

theorem State.correct (p : State x n q bs) (m : margin bs.length≤n) :
    Outcome x 0 (bit (execute q bs)) (contact n (duration bs.length)+20) := by
  have g := p.finish.alarm (by unfold margin at m;unfold duration;omega)
  rw [(fixed _).1] at g
  cases e : bit (execute q bs) with
  | false =>
    rw [e,Outcome] at g
    rw [Outcome]
    simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_add] at g ⊢
    have f : ∀i,¬detector.fires (run x i) := by
      intro i
      by_cases u : i<contact n (duration bs.length)+due false true false false
      · exact g.1 _ (by omega) u
      exact g.2 _ (by omega)
    exact ⟨fun i _ _ => f i,fun i _ => f i⟩
  | true => rw [e] at g;exact g

theorem State.exposed (as : Bits) (p : State x n q (as++bs)) :
    Strip (run x (duration as.length)) (origin n bs.length) 5 (word (execute q as)) :=
  (across as p).1

theorem State.diagnostic (as : Bits) (p : State x n q (as++bs))
    (m : margin bs.length≤n) (v : Q) :
    detector.eventually (put (run x (duration as.length)) (origin n bs.length) v) ↔
      bit (execute v bs)=true :=
  outcome (((across as p).replace v).correct m)

theorem west (n : Nat) (bs : Bits) :
    Past (chain n bs) (Restart.base (extent n (duration bs.length))) := by
  induction bs with
  | nil => exact Port.lower false true n
  | cons b bs ih =>
    let j := origin n (b::bs).length
    have l : Restart.base (extent n (duration bs.length))≤j-6 := by
      unfold Restart.base j origin port center
      rw [List.length_cons];omega
    have z := ih.underneath l (tone b) 13
    rw [show Restart.base (extent n (duration (b::bs).length))=
      Restart.base (extent n (duration bs.length))-4*↑(13:Nat) by
      unfold Restart.base extent contact duration;rw [List.length_cons];omega]
    intro i hi
    rw [chain,paint,if_pos (by change i<j-19;omega)]
    exact z _ hi

end Rule30.HiddenTile.Difference.Pivot.Five
