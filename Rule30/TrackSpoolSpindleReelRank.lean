import Rule30.TrackSpoolSpindleReelFixed

/-!
Normalize a short one-hot frame before computing physical offsets.
For a width W and one mark at j≤W, the substituted word is
    0^j P 0^(W-j).
Assign a mandatory zero to every slot except the last, placed
after the conditional copy of P. This gives exactly that word for
every j, without putting j in the rank controls. The same convention
works on width-zero frames and concatenations of unequal widths.
-/
namespace Rule30.TrackSpool.Spindle.Reel.Rank
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option maxHeartbeats 3000000

def segment (P : Word) (pad a : Bool) :=
  (if a then P else [])++(if pad then [false] else [])

def normalize (P : Word) : Word → Word → Word
  | q::qs,b::bs => segment P q b++normalize P qs bs
  | _,_ => []

def pattern (n : Nat) := List.replicate n true++[false]
def guide (widths : List Nat) := widths.flatMap pattern

inductive Fits : List Nat → Word → Prop where
  | empty : Fits [] []
  | add {ns : List Nat} {w : Word} {j n : Nat}
      (l : j≤n) (e : Fits ns w) :
      Fits (n::ns) (Track.frame [true] j n++w)

theorem pattern_length (n : Nat) : (pattern n).length=n+1 := by simp [pattern]

theorem frame_length (j n : Nat) (l : j≤n) :
    (Track.frame [true] j n).length=n+1 := by
  rw [Track.frame_length _ l,List.length_singleton,Nat.add_comm]

theorem normalize_append (P v u g f : Word) (l : v.length=u.length) :
    normalize P (v++g) (u++f)=normalize P v u++normalize P g f := by
  induction v generalizing u with
  | nil =>
    have : u=[] := List.eq_nil_of_length_eq_zero l.symm
    subst u;rfl
  | cons q v ih =>
    cases u with
    | nil => simp at l
    | cons b u =>
      rw [List.cons_append,List.cons_append,normalize,normalize,ih _ (by simpa using l),
        List.append_assoc]

theorem trailing (P : Word) (n : Nat) :
    normalize P (pattern n) (true::Track.Z n)=P++Track.Z n := by
  cases n with
  | zero => simp [pattern,normalize,segment,Track.Z]
  | succ n =>
    have a : normalize P (pattern n) (Track.Z (n+1))=Track.Z n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pattern,List.replicate_succ,List.cons_append,←pattern,Track.Z,List.replicate_succ,
          ←Track.Z,normalize,ih]
        rw [Track.Z,Track.Z,List.replicate_succ]
        rfl
    rw [pattern,List.replicate_succ,List.cons_append,←pattern,normalize,a,segment]
    simp [Track.Z,List.replicate_succ]

theorem normalize_frame (P : Word) (j n : Nat) (l : j≤n) :
    normalize P (pattern n) (Track.frame [true] j n)=Track.frame P j n := by
  induction j generalizing n with
  | zero =>
    rw [Track.frame,Track.frame,Nat.sub_zero]
    exact trailing P n
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have d (Q : Word) :
          Track.frame Q (j+1) (n+1)=false::Track.frame Q j n := by
        rw [Track.frame,Track.frame,Nat.succ_sub_succ_eq_sub,Track.Z,List.replicate_succ,
          List.cons_append,List.cons_append]
        rfl
      rw [pattern,List.replicate_succ,List.cons_append,←pattern,d,d,normalize,ih _ (by omega)]
      rfl

variable {w : Word} {ns : List Nat}

theorem Fits.length (h : Fits ns w) : (guide ns).length=w.length := by
  induction h with
  | empty => rfl
  | add l _ ih =>
    rw [guide,List.flatMap_cons,←guide,List.length_append,List.length_append,pattern_length,
      frame_length _ _ l,ih]

theorem Fits.same (h : Fits ns w) (P : Word) :
    normalize P (guide ns) w=w.flatMap (Track.emit P) := by
  induction h with
  | empty => rfl
  | add l _ ih =>
    rw [guide,List.flatMap_cons,←guide,normalize_append _ _ _ _ _ (by
        rw [pattern_length,frame_length _ _ l]),normalize_frame _ _ _ l,ih,List.flatMap_append]
    simp only [Track.frame,List.flatMap_append,Track.Alphabet.zero_emit,
      List.flatMap_singleton]
    rfl

end Rule30.TrackSpool.Spindle.Reel.Rank
