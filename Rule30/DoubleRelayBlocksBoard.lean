import Rule30.DoubleRelayBlocksControl

/-!
One autonomous upper tape. The observer has just the row, the opening
position and the binary width. Its complete instruction transcript
matches the ordinary source from entry to the halt or silent label.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Blocks
open Wire (Tape At flow site)
open Fixed (Bits Clear)

def observe (x : Row) (s : Int) (w : Nat) := history (read x s w) x s

theorem plain (ds : Tape) (e : Clear ds) (bs : Bits) (j : Nat) :
    Clear (stripe ds bs j) := by
  induction bs generalizing j with
  | nil => exact fun _ => rfl
  | cons b bs ih => exact (transparent b).join (e.repeat j (ih _))

theorem outcome (bs : Bits) (q : Bool) : flow (deck bs) q=mix (tm (value bs)) q := by
  induction bs generalizing q with
  | nil => rw [value,tm,dif_pos rfl];cases q <;> rfl
  | cons b bs ih =>
    rw [deck,joined,joined,joined,joined,joined,plain unit unitBit _ _ q,
      transparent b q,tailBit,plain back backBit _ _ _,backBit,ih,Fixed.addBit,
      commute b (tm (value bs)),assoc]

theorem heard {x : Row} {m : Nat} {q b : Bool} {bs : Bits}
    (h : At m x (deck (b::bs)) q) :
    Program (begin 0 (value (q::b::bs)))
      (observe x (site m (width (b::bs).length)) (b::bs).length)
      (final (tm (value (q::b::bs)))) := by
  have e := (ordered b bs).program q
  rw [←(fits _).flow q,configured,outcome,commute _ q,←Fixed.addBit] at e
  have v := actuation (m:=m) (p:=plan (b::bs) true) (q:=q) (x:=x) (by rw [configured];exact h)
  rw [configured,length] at v
  rw [observe,controller h,v]
  rw [Part.start,show sum (sum (value bs) b) q=value (q::b::bs) by
    rw [value,value];unfold sum;omega] at e
  exact e

theorem source {x : Row} {m : Nat} {q b : Bool} {bs : Bits}
    (h : At m x (deck (b::bs)) q) : Fixed.sim.Rel (begin 0 (value (q::b::bs))) x :=
  ⟨m,setup b q bs (by rw [configured];exact h)⟩

theorem Program.exact {s z : State} {rs : List Report} (h : Program s rs z) :
    z=iterateSource (Two.step table) s rs.length ∧
    ∀ i<rs.length, ¬stopped table (iterateSource (Two.step table) s i) ∧
      rs[i]?=some (dispatch (iterateSource (Two.step table) s i)) := by
  induction h with
  | done => exact ⟨rfl,fun i l => False.elim (Nat.not_lt_zero _ l)⟩
  | @step s z rs e h ih =>
    refine ⟨ih.1,?_⟩
    intro i l
    cases i with
    | zero => exact ⟨e,rfl⟩
    | succ i => exact ih.2 i (by rw [List.length_cons] at l;omega)

end Rule30.Two.Feedback.Five.Watch.Fold.Blocks
