import Rule30.HiddenTileRestartFour

/-!
Finite encodings for the restart machine. A first comparison of
any length can precede an arbitrary list of certified jobs.
All initial rows have the same two periodic tails. Every time
bound here is determined by lengths, thresholds and guard sizes.
-/
namespace Rule30.HiddenTile.Restart
open Difference (detector stop)
open Balance (launch)

def duration : List Job → Nat
  | [] => 0
  | a::rs => stop a.threshold a.word.length+gap (width rs)+duration rs

def base (n : Nat) : Int := -22-4*↑n

theorem west (rs : List Job) : Past (chain rs) (base (duration rs)) := by
  induction rs with
  | nil => exact fun i _ => rfl
  | cons a rs ih =>
    have z := previous (k:=a.threshold) (w:=a.word) (m:=width rs) ih (by unfold base;omega)
    rw [show base (duration rs)-4*↑(gap (width rs))-4*↑(stop a.threshold a.word.length)=
      base (duration (a::rs)) by rw [duration];unfold base;omega] at z
    intro i hi
    rw [chain];dsimp only
    rw [if_pos (by unfold base launch Balance.port Balance.time at *;omega)]
    exact z i hi

abbrev Bits := List Bool

def install (size : Bits → Nat) (endAt : Bits → Int) (row : Bits → Row) : Encoding where
  left := Difference.west
  right := Station.code.right
  start w := base (size w)
  data w := List.ofFn fun i : Fin (endAt w-base (size w)).toNat =>
    row w (base (size w)+↑i.val)

theorem installed {size : Bits → Nat} {endAt : Bits → Int} {row : Bits → Row} {w : Bits}
    (h : Past (row w) (base (size w))) :
    ∀ i, i<endAt w → (install size endAt row).row w i=row w i := by
  intro i hi
  rw [Encoding.row]
  dsimp only [install]
  split
  · rename_i l
    rw [h _ l]
    have e : ∀ j, Difference.west.read j=decide (j%2=1) := by
      intro j
      simp only [Difference.west,Period.read,List.get_eq_getElem]
      by_cases g : j%2=1
      · simp [g]
      simp [show j%2=0 by omega]
    rw [e];unfold base at *
    by_cases g : i%2=0
    · rw [decide_eq_true g,decide_eq_true (by omega)]
    rw [decide_eq_false g,decide_eq_false (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show base (size w)+↑(i-base (size w)).toNat=i by omega]
  rename_i high
  simp only [List.length_ofFn] at high
  omega

def code (jobs : Bits → List Job) :=
  install (fun w => duration (jobs w)) (fun w => (↑(width (jobs w)):Int)-11)
    (fun w => chain (jobs w))

theorem initial (jobs : Bits → List Job) (w : Bits) :
    machine.Rel (jobs w) ((code jobs).row w) :=
  installed (size:=fun w => duration (jobs w)) (endAt:=fun w => (↑(width (jobs w)):Int)-11)
    (row:=fun w => chain (jobs w)) (w:=w) (west (jobs w))

theorem correct (jobs : Bits → List Job) (w : Bits) :
    detector.eventually ((code jobs).row w) ↔ ∃ a∈jobs w, a.mismatch :=
  answer _ (initial jobs w)

def total (k : Nat) (w : Bits) (rs : List Job) :=
  stop k w.length+gap (width rs)+duration rs

def prepend (limit : Bits → Nat) (firstWord : Bits → Bits) (jobs : Bits → List Job) :=
  install (fun w => total (limit w) (firstWord w) (jobs w))
    (fun w => launch (limit w) (firstWord w).length+234)
    (fun w => plant (limit w) (firstWord w) (width (jobs w)) (chain (jobs w)))

theorem ready (limit : Bits → Nat) (firstWord : Bits → Bits)
    (jobs : Bits → List Job) (w : Bits) :
    Ready ((prepend limit firstWord jobs).row w) (limit w) (firstWord w)
      (width (jobs w)) (chain (jobs w)) := by
  have z := previous (k:=limit w) (w:=firstWord w) (m:=width (jobs w)) (west (jobs w))
    (by unfold base;omega)
  rw [show base (duration (jobs w))-4*↑(gap (width (jobs w)))-4*↑(stop (limit w)
      (firstWord w).length)=base (total (limit w) (firstWord w) (jobs w)) by
      unfold base total;omega] at z
  exact installed (size:=fun w => total (limit w) (firstWord w) (jobs w))
    (endAt:=fun w => launch (limit w) (firstWord w).length+234)
    (row:=fun w => plant (limit w) (firstWord w) (width (jobs w)) (chain (jobs w))) (w:=w) z

theorem any (limit : Bits → Nat) (firstWord : Bits → Bits) (jobs : Bits → List Job) (w : Bits) :
    detector.eventually ((prepend limit firstWord jobs).row w) ↔
      (firstWord w).count true≠limit w ∨ ∃ a∈jobs w, a.mismatch := by
  have h : Answers (chain (jobs w)) (width (jobs w)) (∃ a∈jobs w, a.mismatch) :=
    fun _ s => answer _ s
  exact (ready limit firstWord jobs w).resume (safe _) h

end Rule30.HiddenTile.Restart
