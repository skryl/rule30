import Rule30.TrackAriaCausal

namespace Rule30.TrackAria
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000
open TrackDuet (offset mismatch Tail find found base shift site ray read)

open TrackDuet (Book boot issue Matches)
open ForwardLoom.Spur (heads)

/-- Duet's book stores launch times in its own units. Decode the
    integer and give its rank one extra power of eight per command. -/
def clock (s : Book) (i : Nat) := 2^(3*i)*(s.dates i / TrackDuet.scale)

def sample (x : Row) (E : Nat) (s : Book) (k : Nat) :=
  read (camera x (clip (clock s) k)) E (period k) (beginAt (clock s k))

def controller (P : CTS.Program) (u : Word) (x : Row) (E : Nat) : Nat → Book
  | 0 => boot u
  | k+1 =>
    let s := controller P u x E k
    issue P s k (sample x E s k)

def age (P : CTS.Program) (u : Word) (x : Row) (E k : Nat) :=
  clock (controller P u x E k) k

variable {x : Row} {E k : Nat} {s : Book} {P : CTS.Program} {u : Word}
    (q : Ongoing P u) (g : Strike.Base x 0) (l : Tail x E)

theorem adjust (v : Matches P u k s) (i : Nat) (w : i≤k) :
    clock s i=Z P u i := by
  rw [clock,v.1 i w,TrackDuet.plan,scale,
    Nat.mul_div_cancel_left _ (by decide : 0<TrackDuet.scale)]

include q in
theorem early (k : Nat) : 3*period k≤beginAt (Z P u k) := by
  have a := (enough P u k).resolve_right (q k)
  omega

include q g l in
theorem measured (k : Nat) :
    read (camera x (Z P u)) E (period k) (beginAt (Z P u k))=heads P u k := by
  obtain ⟨b,t,e⟩ := List.exists_cons_of_ne_nil (q k)
  rw [beginAt,Z,e,heads,e,List.headD_cons]
  exact decode g l k (clear q k) _ _

include q g l in
theorem exactSample (v : Matches P u k s) :
    sample x E s k=heads P u k := by
  rw [sample,safeRead (regular P u) (adjust v) _ _ (early q k),measured q g l]

include q g l in
theorem accurate (k : Nat) : Matches P u k (controller P u x E k) := by
  induction k with
  | zero => exact TrackDuet.first _ _
  | succ k ih =>
    rw [controller]
    simp only [exactSample q g l ih]
    exact TrackDuet.issued q ih

include q g l in
theorem ages : age P u x E=Z P u :=
  funext (fun i => adjust (accurate q g l i) i (Nat.le_refl i))

include q g l in
theorem sameFilm (k t : Nat) (a : t≤beginAt (age P u x E k)+3*blockTime) :
    movie x (clip (clock (controller P u x E k)) k) t=
      movie x (age P u x E) t := by
  rw [ages q g l] at a ⊢
  exact saved (regular P u) (adjust (accurate q g l k)) x a

include q g l in
theorem current (k : Nat) :
    let z := age P u x E
    read (camera x z) E (period k) (beginAt (z k))=heads P u k ∧
      sample x E (controller P u x E k) k=read (camera x z) E (period k) (beginAt (z k)) := by
  rw [ages q g l]
  dsimp only
  rw [measured q g l]
  exact ⟨rfl,exactSample q g l (accurate q g l k)⟩

end Rule30.TrackAria
