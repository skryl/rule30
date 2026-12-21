import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialBits

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
An incoming countdown and the initial register phase are separate
operands. Every pulse increments that phase. At each pulse boundary
the complete low code is visible and higher stock remains arbitrary.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

variable {p : Source} {c : Bool}

def time (p : Source) (k : Nat) := p.word.length*k

def Feeds (p : Source) (x : Tape) (n i : Nat) :=
  trace (steps x (time p i)) n (time p i)=route p i

theorem size (p : Source) (k : Nat) : (route p k).length=time p k := by
  rw [time,route,train_len,List.length_nil,Nat.add_zero]

theorem qfeeds (h : Distance x n i) : Feeds quick x n i := h

theorem tfeeds (h : live x n i c) : Feeds slow x n i := by
  have e := (Live.split h).1
  change At (steps x (route slow i).length) n (route slow i) at e
  rw [At,size] at e
  exact e

theorem Feeds.firsts (h : Feeds p x n i) (e : j≤i) : Feeds p x n j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [Feeds,time,Nat.mul_add,steps_add,Nat.add_comm (p.word.length*j),Profile.join,
    reverse_cancel,route,Nat.add_comm j m,append_train] at h
  have a : (trace (steps (steps x (p.word.length*j)) (p.word.length*m)) n
    (p.word.length*m)).length=(Twin.train p.word [] m).length :=
    (Counter.size _ _ _).trans (size p m).symm
  exact (List.append_inj h a).2

theorem arrive (h : Feeds p x n i) (e : j≤i) (d : drop x n=s) :
    drop (steps x (time p j)) n=applyAt p j s := by
  rw [Repeat.before,show trace _ _ _=_ from h.firsts e,d]
  rfl

def payload (p : Source) (k r : Nat) (s : Tape) :=
  Rec.concat (cell p r) (pin p k) s

theorem read (h : Feeds p x n i) (e : j≤i) (d : drop x n=payload p k r s) :
    ∀l<pin p k,steps x (time p j) (n+l)=cell p (j+r) l := by
  have g : ∀l<pin p k,payload p k r s l=cell p r l := fun _ h => if_pos h
  intro l hl
  change drop (steps x _) n l=_
  rw [arrive h e d,add]
  exact fillLocalMany g _ _ hl

def Match (p : Source) (x : Tape) (n k t : Nat) :=
  ∀l<k,x (n+pin p l)=cell p t (pin p l)

theorem residue (h : Feeds p x n i) (e : j≤i) (d : drop x n=payload p k r s) :
    Match p (steps x (time p j)) n k t ↔ (j+r)%2^k=t%2^k := by
  rw [←decode (p:=p)]
  constructor <;> intro g l hl
  · rw [←read h e d _ (monotone p hl)]
    exact g _ hl
  rw [read h e d _ (monotone p hl)]
  exact g _ hl

theorem literal (h : Feeds p x n i) (e : j≤i) (d : drop x n=payload p k r s) :
    steps x (time p j) (n+pin p k)=
      (cell p (j+r) (pin p k) ^^ cell p r (pin p k) ^^ s 0) := by
  have g : ∀l<pin p k,payload p k r s l=cell p r l := fun _ h => if_pos h
  have a := Machine.Fixed.delta (route p j) g
  have q : payload p k r s (pin p k)=s 0 := by
    rw [payload,Rec.concat,if_neg (by omega),Nat.sub_self]
  rw [q] at a
  change drop (steps x _) n _=_
  rw [arrive h e d,add]
  exact (by decide : ∀u v a b : Bool,(u ^^ v)=(a ^^ b) → u=(v ^^ b ^^ a)) _ _ _ _ a

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
