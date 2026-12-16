import Rule30.TrackLyricWire

namespace Rule30.TrackLyric
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000
open TrackAria (S ratio rank period beginAt)
open TrackDuet (Book boot issue Matches Tail)
open ForwardLoom.Spur (heads)

open TrackDuet (read)
open TrackAria (Fixed Loaded)

def clock (P : CTS.Program) (u : Word) (s : Book) (i : Nat) :=
  2^(6*index (slot P u i)-3*i)*(s.dates i / TrackDuet.scale)

def sample (P : CTS.Program) (u : Word) (x : Row) (E : Nat) (η : Lane) (s : Book) (k : Nat) :=
  let Y := clock P u s
  read (camera x (wire P u (history η k) Y)) E (span (slot P u k)) (beginAt (Y k))

def controller (P : CTS.Program) (u : Word) (x : Row) (E : Nat) (η : Lane) : Nat → Book
  | 0 => boot u
  | k+1 =>
    let s := controller P u x E η k
    issue P s k (sample P u x E η s k)

def ages (P : CTS.Program) (u : Word) (x : Row) (E : Nat) (η : Lane) (k : Nat) :=
  clock P u (controller P u x E η k) k

variable {x : Row} {E k : Nat} {s : Book} {P : CTS.Program} {u : Word} {η : Lane}
    (q : Ongoing P u) (g : Strike.Base x 0) (l : Tail x E) (w : Drop P u η)

theorem adjust (v : Matches P u k s) (i : Nat) (a : i≤k) :
    clock P u s i=Z P u i := by
  have e := indexLarge (slot P u i)
  have b : i≤slot P u i := Nat.le_add_left _ _
  rw [clock,v.1 i a,TrackDuet.plan,Nat.mul_div_cancel_left _ (by decide : 0<TrackDuet.scale),
    TrackChorus.A,Z,Queue.formula,Queue.formula,←Nat.mul_assoc,←Nat.pow_add,
    Nat.sub_add_cancel (by omega)]

include q g l w in
theorem measured (k : Nat) :
    read (camera x (route P u η)) E (span (slot P u k)) (beginAt (Z P u k))=
      heads P u k := by
  obtain ⟨b,t,e⟩ := List.exists_cons_of_ne_nil (q k)
  rw [beginAt,Z,e,heads,e,List.headD_cons]
  exact decode (proper q w) g l _ (untouched (proper q w) _) _ _

include q g l w in
theorem exactSample (v : Matches P u k s) :
    sample P u x E η s k=heads P u k := by
  have c := causal q (clock P u s) η (k:=k) (fun i a => adjust v i (Nat.le_of_lt a))
  have a := lower q k
  simp only [sample,adjust v k (Nat.le_refl _)]
  rw [safeRead c x E (r:=slot P u k) (by omega),measured q g l w]

include q g l w in
theorem accurate (k : Nat) : Matches P u k (controller P u x E η k) := by
  induction k with
  | zero => exact TrackDuet.first _ _
  | succ k ih =>
    rw [controller]
    simp only [exactSample q g l w ih]
    exact TrackDuet.issued q ih

include q g l w in
theorem dates : ages P u x E η=Z P u :=
  funext (fun i => adjust (accurate q g l w i) i (Nat.le_refl _))

include q g l w in
theorem sameFilm (k t : Nat) (a : t≤beginAt (ages P u x E η k)+3*blockTime) :
    movie x (wire P u (history η k) (clock P u (controller P u x E η k))) t=
      movie x (wire P u η (ages P u x E η)) t := by
  rw [dates q g l w] at a ⊢
  exact prefixRows (causal q _ _ (k:=k)
    (fun i d => adjust (accurate q g l w k) _ (Nat.le_of_lt d))) x t a

end Rule30.TrackLyric
