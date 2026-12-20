import Rule30.TrackSpoolEnd

/-! Decode from a current row alone at each of the first three
pass boundaries and at installation. Scan for the end guard until
the first success. A finite probe budget is used to state exactly
when this process returns, without assuming the width. -/
namespace Rule30.TrackSpool.Lanes
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Window
set_option Elab.async false
set_option maxRecDepth 5000

def probe (x : Row) (z : Int) (t fuel : Nat) :=
  (List.range fuel).find? (flag x z t)

theorem search {x : Row} {z : Int} {t n : Nat} (p : Count x z t n) (fuel : Nat) :
    probe x z t fuel=if n<fuel then some n else none := by
  induction fuel with
  | zero => simp [probe]
  | succ k ih =>
    rw [probe,List.range_succ,List.find?_append,←probe,ih]
    rcases Nat.lt_trichotomy k n with h|rfl|h
    · rw [if_neg (by omega),if_neg (by omega)]
      simp [p.2 _ h]
    · rw [if_neg (by omega),if_pos (by omega)]
      simp [p.1]
    rw [if_pos h,if_pos (by omega)]
    rfl

def here (x : Row) (z : Int) (k : Nat) (v : Bool) :=
  if v then yTape x (focus z k+367) (capacity k) else xTape x (focus z k) (capacity k)
def early (x : Row) (z : Int) (v : Bool) : Nat → Word
  | 0 => []
  | n+1 =>
    (here x z 0 v).tape.drop (if v then 12 else 8) ++ early x (z+pitch) v n
def later (x : Row) (z : Int) (p v : Bool) : Nat → Word
  | 0 | 1 => []
  | n+2 =>
    select p v (here x (z+pitch) 1 v).tape ++ later x (z+pitch+pitch) p v n
def phaseBit (x : Row) (z : Int) (n k : Nat) (v : Bool) :=
  if n=0 then flag x z (ticks k v) 0 else x (tap z n k v)
def body (x : Row) (z : Int) (n k : Nat) (v : Bool) : Config :=
  ⟨Weave.slot (phaseBit x z n k v),
    if k=0 then early x z v n else later x z (phase n) v n⟩
def decode (x : Row) (z : Int) (k : Nat) (v : Bool) (fuel : Nat) :=
  (probe x z (ticks k v) fuel).map fun n => body x z n k v

theorem firstHere (x : Row) (z : Int) (v : Bool) (n : Nat) :
    early (run x (ticks 0 v)) z v n=front x z v n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [early,front,ih];rfl

theorem laterHere (x : Row) (z : Int) (p v : Bool) (n : Nat) :
    later (run x (ticks 1 v)) z p v n=back x z p v n := by
  induction n using Nat.strongRecOn generalizing z with
  | ind n ih =>
    match n with
    | 0 | 1 => rfl
    | n+2 => rw [later,back,ih n (by omega)];rfl

theorem observed (k : Nat) (v : Bool) (l : k≤1) : date (ticks k v) := by
  cases v <;> simp [date,ticks] <;> omega

theorem tapTag (bs : Word) (z : Int) (k : Nat) (v : Bool) (l : k≤1) :
    phaseBit (run (tagged z bs) (ticks k v)) z bs.length k v=track bs.length k := by
  have m : ticks k v≤742 := by cases v <;> simp [ticks] <;> omega
  have d : z+↑(ticks k v)+1000≤tap z bs.length k v ∧
      tap z bs.length k v≤z+↑(ticks k v)+1004 := by
    unfold tap Window.phase
    split <;> first | omega | split <;> omega
  cases bs with
  | nil =>
    rw [phaseBit,List.length_nil,if_pos rfl,seen _ [] 0 _ (by decide) (observed _ _ l)]
    simp [track,phase]
  | cons b bs =>
    have g := head (readyTag z (b::bs))
    have r := head (ready z (b::bs))
    rw [phaseBit,if_neg (by simp),cone g _ _ (by omega) (by omega),
      ←cone r _ _ (by omega) (by omega),cursor _ _ _ _ l]

theorem fromRow (bs : Word) (z : Int) (k : Nat) (v : Bool) (l : k≤1) :
    body (run (tagged z bs) (ticks k v)) z bs.length k v=Code.epoch (raw bs) (2*k+v.toNat) := by
  rw [body,tapTag _ _ _ _ l]
  rcases show k=0 ∨ k=1 by omega with rfl|rfl
  · rw [if_pos rfl,firstHere,opened (readyTag _ _),firstPass];rfl
  rw [if_neg (show (1:Nat)≠0 by decide),laterHere,returned (readyTag _ _),secondPass];rfl

theorem exactRead (bs : Word) (k : Nat) (v : Bool) (l : k≤1) (fuel : Nat) :
    decode (run (fenced.row bs) (ticks k v)) 252 k v fuel=
      if bs.length<fuel then some (iterateSource CTS.next (raw bs)
        (Code.elapsed (raw bs) (2*k+v.toNat))) else none := by
  rw [decode,build,search (count 252 bs _ (observed _ _ l)),Code.source]
  split
  · exact congrArg some (fromRow bs 252 k v l)
  rfl

theorem letter (bs : Word) (n : Nat) (l : n<bs.length) :
    fenced.row bs (252+pitch*n-2)=bs[n] := by
  have h := readyTag 252 bs n bs[n] (List.getElem?_eq_getElem l)
  rw [build,h _ (by omega) (by omega),lane,Window.input,Window.start,if_pos rfl]
  cases bs[n] <;> rfl

theorem injective {u v : Word} (e : fenced.row u=fenced.row v) : u=v := by
  have a := count 252 u 0 (by unfold date;decide)
  have b := count 252 v 0 (by unfold date;decide)
  rw [←build,e] at a
  rw [←build] at b
  have h := unique a b
  apply List.ext_getElem?
  intro i
  by_cases q : i<u.length
  · rw [List.getElem?_eq_getElem q,List.getElem?_eq_getElem (show i<v.length by omega),
      ←letter u i q,e,letter]
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

end Rule30.TrackSpool.Lanes
