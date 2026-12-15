import Rule30.CompassBellCrestGrowthEdge

/-!
A source-independent stretching of complete triples. Keep x y z,
then copy z into both ends of q additional triples. The partial
final triple is untouched. This is a fixed-length block substitution
on complete triples, with no inspection of earlier or later blocks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Growth
open Pulse (Word)
open Queue.Flare.Relay (copies block)

def pad (z : Bool) : Nat → Word
  | 0 => []
  | q+1 => z::false::z::pad z q

def expand (q : Nat) : Word → Word
  | x::y::z::w => x::y::z::(pad z q++expand q w)
  | w => w

def unpack (q : Nat) : Nat → Word → Word
  | m+1,x::y::z::w => x::y::z::unpack q m (w.drop (3*q))
  | _,w => w

theorem padding (z : Bool) (q : Nat) : (pad z q).length=3*q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [pad,List.length_cons,List.length_cons,List.length_cons,ih];omega

theorem length (q : Nat) (w : Word) :
    (expand q w).length=w.length+3*(w.length/3)*q := by
  match w with
  | [] => simp [expand]
  | [x] => simp [expand]
  | [x,y] => simp [expand]
  | x::y::z::w =>
    simp only [expand,List.length_cons,List.length_append,padding,length q w]
    rw [show (w.length+1+1+1)/3=w.length/3+1 by omega,Nat.mul_add,Nat.add_mul]
    omega

theorem recover (q m : Nat) (w : Word) (h : w.length≤m) :
    unpack q m (expand q w)=w := by
  induction m generalizing w with
  | zero =>
    have a : w=[] := List.eq_nil_of_length_eq_zero (by omega)
    rw [a];rfl
  | succ m ih =>
    match w with
    | [] => rfl
    | [x] => rfl
    | [x,y] => rfl
    | x::y::z::w =>
      simp only [List.length_cons] at h
      rw [expand,unpack,←padding z,List.drop_left,ih _ (by omega)]

theorem injective {q : Nat} {w v : Word} (h : expand q w=expand q v) : w=v := by
  let n := w.length+v.length
  rw [←recover q n w (by unfold n;omega),h,recover q n v (by unfold n;omega)]

def extra (q : Nat) (z : Bool) := if z then copies q else []

theorem padPass (q : Nat) (z : Bool) (w : Word) :
    Trip 0 (pad z q++w) q (w++extra q z) := by
  induction q generalizing w with
  | zero => exact ⟨by cases z <;> simp [state,iterateSource,pad,extra,copies],fun _ l => by omega⟩
  | succ q ih =>
    have g := step3 0 z z (pad z q++w)
    rw [List.append_assoc] at g
    have a := g.extend (ih (w++(left z++right 0 z)))
    rw [List.append_assoc,Nat.add_comm 1 q] at a
    have f : (left z++right 0 z)++extra q z=extra (q+1) z := by cases z <;> rfl
    rw [f] at a
    exact a

theorem stretch (q : Nat) (x z : Bool) (w : Word) :
    Trip 0 (x::false::z::(pad z q++w)) (q+1) (w++(left x++right q z)) := by
  have g := step3 0 x z (pad z q++w)
  rw [List.append_assoc] at g
  have a := g.extend (padPass q z (w++(left x++right 0 z)))
  rw [List.append_assoc,Nat.add_comm 1 q] at a
  have f : (left x++right 0 z)++extra q z=left x++right q z := by
    cases x <;> cases z <;> rfl
  rw [f] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Growth
