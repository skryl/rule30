import Rule30.WatchHeadCanalBarsPass

/-! Both bar choices preserve the signed input to the following
records. The unmarked families keep rewriting a nonempty tape. -/
namespace Rule30.SparseTag.Square.Bars
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (put emit retain)
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect renaming rank → signedRank
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)
open Depth (Walk)
set_option maxRecDepth 4500

def block (v : Bool) : Bits := if v then [true,false,true,false] else [false,false]
def text : Bits → Bits
  | [] => []
  | v::xs => block v++text xs

theorem represented (xs : Bits) : tokens xs=letters (text xs) := by
  induction xs with
  | nil => rfl
  | cons v xs h => rw [tokens,text,h,letters,letters,List.map_append];cases v <;> rfl

theorem unchanged (xs : Bits) : (text xs).foldl put (-1)=(-1) := by
  induction xs with
  | nil => rfl
  | cons v xs h =>
    rw [text,List.foldl_append,show (block v).foldl put (-1)=(-1) by cases v <;> decide]
    exact h

theorem start {w : Bits} {x : Line}
    (p : Sweep 0 w 0 (stream x) False) (xs : Bits) :
    Sweep 0 (input xs w) 0 (stream (tokens xs++x)) False := by
  rw [stream_append]
  exact ((warm xs).join p).iff (by simp)

theorem tie (n : Nat) (xs : Bits) (i : Nat) (z : Bool) (h : i≤n) :
    Sweep 0 (input xs (defect n i z)) 0
      (stream (book [text xs++body (armSize n) (armSize n)])) False := by
  have a := start (cancellation n i z h) xs
  rw [Depth.low,represented] at a
  simpa only [book,List.flatMap_cons,List.flatMap_nil,List.append_nil,SparseTag.closed,letters,
    List.map_append,List.append_assoc] using a

theorem equal (n : Nat) (xs : Bits) :
    signedRank (text xs++body (armSize n) (armSize n))=0 := by
  rw [signedRank,List.foldl_append,unchanged,←signedRank,position,Int.sub_self]

theorem openTape (n : Nat) (xs : Bits) (i : Nat) :
    Sweep 0 (input xs (Pivot.missing n i)) 0
      (stream (letters (text xs++Pivot.bodyAt n i))) False := by
  have a := start (Pivot.prep n i) xs
  rw [represented] at a
  simpa only [letters,List.map_append] using a

theorem never (n : Nat) (xs w : Bits) (p : Pivot.domain n w) (e : w≠intact n) :
    ¬Reaches (CTS.initial program (input xs w)) := by
  change ¬Reaches (atPhase 0 (input xs w))
  rcases p with (g|⟨i,h,z,rfl⟩)|⟨i,_,rfl⟩
  · exact False.elim (e g)
  · rw [(tie n xs i z (Nat.le_of_lt h)).whole,false_or]
    exact fun q => (signal _).mp q (by simp [zero,equal])
  rw [(openTape n xs i).whole,false_or]
  exact openEnd (-1) _

private theorem retained (z : Int) (xs : Bits) (h : false∈xs) : false∈retain z xs := by
  induction xs generalizing z with
  | nil => simp at h
  | cons x xs ih =>
    rw [retain,List.mem_append]
    rcases List.mem_cons.mp h with rfl|g
    · exact .inl (by simp [emit])
    exact .inr (ih _ g)

private theorem nonempty {xs : Bits} (h : false∈xs) : stream (letters xs)≠[] := by
  intro e
  have g := lineSize (letters xs)
  rw [e,List.length_nil,letters,List.length_map] at g
  have s : 0<xs.length := List.length_pos_of_mem h
  omega

private theorem writing (z : Int) (xs : Bits) (h : false∈xs) (k : Nat) :
    ¬CTS.halted (At (atPhase (gate z) (stream (letters xs))) k) := by
  induction k using Nat.strongRecOn generalizing z xs with
  | ind k ih =>
    have a := Walk.pass (update z xs)
    by_cases g : k<(stream (letters xs)).length
    · exact a.live (nonempty (retained z xs h)) k g
    have l : 0<(stream (letters xs)).length := by
      cases e : stream (letters xs) with
      | nil => exact False.elim (nonempty h e)
      | cons => exact Nat.zero_lt_succ _
    rw [show k=(stream (letters xs)).length+(k-(stream (letters xs)).length) by omega,
      SparseTag.plus,a.1]
    exact ih _ (by omega) _ _ (retained _ _ h)

theorem across {w : Bits} {x : Line}
    (p : Sweep 0 w 0 (stream x) False)
    (g : ∀j,¬CTS.halted (At (atPhase 0 (stream x)) j)) (i : Nat) :
    ¬CTS.halted (state program w i) := by
  have f := Walk.pass p
  by_cases l : i<w.length
  · exact f.live (g 0) i l
  change ¬CTS.halted (At (atPhase 0 w) i)
  rw [show i=w.length+(i-w.length) by omega,SparseTag.plus,f.1]
  exact g _

theorem live (n : Nat) (xs w : Bits) (p : Pivot.domain n w) (e : w≠intact n) (j : Nat) :
    ¬CTS.halted (state program (input xs w) j) := by
  rcases p with (g|⟨i,h,z,rfl⟩)|⟨i,_,rfl⟩
  · exact False.elim (e g)
  · exact across (tie n xs i z (Nat.le_of_lt h)) (History.rewrites _ (equal n xs)) j
  exact across (openTape n xs i) (writing (-1) (text xs++Pivot.bodyAt n i) (by simp [Pivot.bodyAt,body])) j

end Rule30.SparseTag.Square.Bars
