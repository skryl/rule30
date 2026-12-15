import Rule30.CompassBellCrestGrowthExpand

/-!
Before generated data is read, every complete source input triple
corresponds to q+1 ordinary triples in the expanded word. After that
the comparison proceeds one for one, including subsequent growth.
The schedule depends only on q and the initial length.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Growth
open Pulse (Word)
open Queue.Flare.Relay (copies)
open Ribbon (feed feedMore)

def offset (q : Nat) (w : Word) (k : Nat) := k+min k (w.length/3)*q

theorem offZero (q : Nat) (w : Word) : offset q w 0=0 := by simp [offset]

theorem offShort (q : Nat) (w : Word) (l : w.length<3) : offset q w=id := by
  funext k
  simp [offset,show w.length/3=0 by omega]

theorem offNext (q : Nat) (x y z : Bool) (w : Word) (k : Nat) :
    offset q (x::y::z::w) (1+k)=q+1+offset q w k := by
  simp only [offset,List.length_cons]
  rw [show min (1+k) ((w.length+1+1+1)/3)=min k (w.length/3)+1 by omega,Nat.succ_mul]
  omega

private theorem repeated (q : Nat) : ∃ es, feed es=copies q := by
  induction q with
  | zero => exact ⟨[],rfl⟩
  | succ q ih =>
    obtain ⟨es,h⟩ := ih
    exact ⟨true::false::es,by rw [copies,←h];rfl⟩

private theorem available (q : Nat) (x z : Bool) : ∃ es, feed es=left x++right q z := by
  obtain ⟨es,h⟩ := repeated q
  cases z with
  | false => exact ⟨left x,by cases x <;> rfl⟩
  | true =>
    cases x with
    | false => exact ⟨false::es,by rw [right,←h];rfl⟩
    | true => exact ⟨true::false::es,by rw [right,←h];rfl⟩

private theorem inductionOn (q : Nat) (w es : Word) :
    Match q (w++feed es) (expand q w++feed es) (offset q w) := by
  match w with
  | [] =>
    rw [offShort q [] (by decide)]
    exact tokens q es
  | [x] =>
    rw [offShort q [x] (by simp)]
    exact edgeOne q x es
  | [x,y] =>
    rw [offShort q [x,y] (by simp)]
    exact edgeTwo q x y es
  | x::y::z::w =>
    rw [expand]
    cases y with
    | true => exact Match.start (front _ _ _) (front _ _ _) (offZero ..)
    | false =>
      obtain ⟨u,h⟩ := available q x z
      have a := step3 q x z (w++feed es)
      have b := stretch q x z (expand q w++feed es)
      rw [List.append_assoc,←h,←feedMore] at a b
      rw [←List.append_assoc (pad z q)] at b
      exact Match.shift a b (offNext q x false z w) (inductionOn q w (es++u))

theorem comparison (q : Nat) (w : Word) : Match q w (expand q w) (offset q w) := by
  simpa only [show feed []=[] by rfl,List.append_nil] using inductionOn q w []

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Growth
