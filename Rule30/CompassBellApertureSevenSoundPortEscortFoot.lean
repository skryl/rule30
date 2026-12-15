import Rule30.CompassBellApertureSevenSoundPortEscortExact

/-!
At the same address, every extension of the terminal flag by
a zero and any suffix has its first differing ray exactly at
the delimiter. Its next two rays are independent of the suffix.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock precision)
open Tide (address command crest pivot spot)
open Pulse (Word)
open Ruler (frame)

variable {c : Clock} {i m n : Nat} {v : Word}

theorem periodic (c : Clock) {n m k : Nat}
    (h : (c.E+n)%2^k=(c.E+m)%2^k) :
    ∀z>c.tap k,c.row n z=c.row m z := by
  have a (s : Nat) (e : (c.E+s)%2^k=(c.E+m)%2^k) :
      c.matchesAt (c.row s) (c.row (c.offset (c.E+m) k)) k=true :=
    (c.test ..).mpr e
  intro z l
  by_cases u : z≤c.d
  · exact ((c.band ..).mp (a n h) z l u).trans ((c.band ..).mp (a m rfl) z l u).symm
  rw [c.fixed _ _ (by omega),c.fixed _ _ (by omega)]

theorem extra (i : Nat) (v : Word) :
    Queue.launch (address i) (crest++false::v)=
      stamp i+2^(address i+179)+2^(address i+180)*Queue.body v := by
  rw [Queue.added,Queue.body,show Queue.limit (address i) crest=address i+177 from rfl]
  have g : ∀n : Nat,4+2*false.toNat+8*n=4+8*n := fun _=>by simp [Bool.toNat]
  rw [g,Nat.mul_add,show address i+179=address i+177+2 from rfl,
    show address i+180=address i+177+3 from rfl,Nat.pow_add 2 (address i+177) 2,
    Nat.pow_add 2 (address i+177) 3,←Nat.mul_assoc]
  rw [show (2:Nat)^3=8 by decide]
  unfold stamp
  omega

theorem split (i : Nat) (v : Word) :
    ∃s,Queue.launch (address i) (crest++false::v)=longer i+2^(address i+181)*s := by
  refine ⟨Queue.body v/2,?_⟩
  rw [show crest++false::v=(crest++[false])++v by rw [List.append_assoc];rfl,Queue.added,
    show Queue.limit (address i) (crest++[false])=address i+180 from rfl,
    show address i+181=address i+180+1 from rfl,Nat.pow_succ 2 (address i+180),
    Nat.mul_assoc,Queue.twice,Nat.add_comm]
  rfl

theorem referenceAt (c : Clock) (i : Nat) :
    c.E+reference c i=stamp i+2^(address i+180)*(c.E+1) := by
  rw [reference,c.offset_age,length]

theorem later (e : c.E+n=Queue.launch (address i) (crest++false::v)) :
    Rightmost (c.row n) (c.row (reference c i)) (endRay c i) := by
  have h : (c.E+n)%2^(address i+180)=
      (c.E+(reference c i+2^(address i+179)))%2^(address i+180) := by
    rw [e,extra,Nat.add_mul_mod_self_left,←Nat.add_assoc,referenceAt,
      Nat.add_right_comm (stamp i) (_ * _),Nat.add_mul_mod_self_left]
  have g := periodic c h
  have a := c.front (reference c i) (address i+179)
  have d : c.tap (address i+180)<endRay c i := c.decrease _
  refine ⟨?_,fun z l=>(g _ (by omega)).trans (a.2 _ l)⟩
  rw [g _ d]
  exact a.1

theorem active (a : Calibrated c i) (e : c.E+n=Queue.launch (address i) (true::v)) :
    c.row n (pivot c i)=false := by
  have h (v : Word) : Queue.launch (address i) (true::v)%2^(address i+2)=
      Queue.launch (address i) [true]%2^(address i+2) := by
    rw [show true::v=[true]++v from rfl,Queue.added,
      show Queue.limit (address i) [true]=address i+2+1 from rfl,Nat.pow_succ,Nat.mul_assoc,
      Nat.add_comm,Nat.add_mul_mod_self_left]
  have b : (c.E+n)%2^(address i+2)=(c.E+reference c i)%2^(address i+2) := by
    rw [e,referenceAt,show address i+180=address i+2+178 by omega,
      Nat.pow_add 2 (address i+2) 178,Nat.mul_assoc,Nat.add_mul_mod_self_left,
      stamp,show crest=true::crest.tail from rfl,h,h crest.tail]
  exact (periodic c b _ (c.decrease (address i+1))).trans a.1.read

theorem ordinary (a : Calibrated c i) (e : c.E+n=Queue.launch (address i) (false::v)) :
    c.row n (pivot c i)=true := by
  have h : c.E+(n+2^(address i+1))=Queue.launch (address i) (true::v) := by
    rw [←Nat.add_assoc,e,Queue.formula,Queue.formula,Queue.body,Queue.body,Nat.pow_succ]
    simp [Bool.toNat,Nat.mul_add]
    omega
  have b := (c.front n (address i+1)).1
  change c.row _ (pivot c i)≠c.row _ (pivot c i) at b
  rw [Bool.eq_not_of_ne (Ne.symm b),active a h]
  rfl

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
