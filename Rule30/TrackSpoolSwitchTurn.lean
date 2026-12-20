import Rule30.TrackSpoolSwitch

/-! When P has even length, a substituted copy of P preserves
the scanning bit. A singleton zero flips it. The full next
turn therefore has three productive lanes per selected site,
even when the global phase chooses another substitution. -/
namespace Rule30.TrackSpool.Switch
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1500000

def finish (q : Bool) : Word → Bool
  | [] => q
  | b::bs => finish (Cross.next q b) bs

def piece (P : Word) (p q b : Bool) :=
  if b then ((Track.machine P).walk p q P).2 else if q then [] else [false]

def writes (P : Word) (p q : Bool) : Word → Word
  | [] => []
  | b::bs => piece P p q b ++ writes P p (Cross.next q b) bs

variable {P w : Word} {h t : Nat}

theorem carry (P : Word) (p q : Bool) (w : Word) :
    ((Track.machine P).walk p q w).1=if w.length%2=0 then q else !q := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    rw [Weave.Machine.walk,List.length_cons]
    dsimp only
    rw [ih]
    by_cases l : w.length%2=0
    · rw [if_pos l,if_neg (by omega)]
      cases q <;> rfl
    rw [if_neg l,if_pos (by omega)]
    cases q <;> rfl

theorem single (e : P.length%2=0) (p q b : Bool) :
    (Track.machine P).walk p q (Track.emit P b)=(Cross.next q b,piece P p q b) := by
  cases b
  · cases p <;> cases q <;> rfl
  rw [Track.emit,if_pos rfl,piece,if_pos rfl,Cross.next,if_pos rfl]
  have f := carry P p q P
  rw [if_pos e] at f
  exact Prod.ext f rfl

theorem next (e : P.length%2=0) (p q : Bool) (w : Word) :
    (Track.machine P).walk p q (w.flatMap (Track.emit P))=(finish q w,writes P p q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    rw [List.flatMap_cons,Weave.Machine.append,single e]
    dsimp only
    rw [ih];rfl

theorem after (e : P.length%2=0) (l : w.length=full h t) :
    round P w (h+3)=(finish (phase t) (select h t w),
      writes P (phase t) (phase t) (select h t w)) := by
  change (Track.machine P).turn (round P w (h+2))=_
  rw [expansion P l];exact next e _ _ _

theorem computed (q : Bool) (w : Word) : (Depth.scan 0 q w).1=finish q w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    rw [Depth.scan,finish]
    dsimp only
    rw [ih];rfl

theorem parity (t : Nat) (v : Word) :
    finish (phase t) v=if v.count false%2=1 then !phase t else phase t := by
  rw [←computed,Depth.carry]
  by_cases e : v.count false%2=1 <;> simp [e]

end Rule30.TrackSpool.Switch
