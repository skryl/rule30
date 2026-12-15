import Rule30.CompassQueueFlarePortOuter

/-!
A second stationary detector local to the eight-cell Flare port.
The five adjacent cells 11101 qualify the request on ordinary ticks,
including all intermediate ticks of each earlier successful wait.
There are no assumptions on the free higher cells.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Early
open Queue.Flare
open Queue.Flare.Port (Ready Waiting Call request firstRequest)
open Center.Reverse (word short)

def sign (a : Int) : Detector := ⟨a+4,[true,true,true,false,true],by decide⟩

def First (x : Row) (a : Int) (t : Nat) :=
  (sign a).fires (run x t) ∧ ∀ j<t, ¬(sign a).fires (run x j)

variable {x : Row} {a : Int} {j t n : Nat}

set_option maxHeartbeats 2000000 in
private theorem exclusion : ∀ u : Fin 11, bit (51+39*↑u.val)=true →
    ∀ p : Fin 128, (Queue.Flare.Port.hold u.val).testBit (16*p.val+11)=false := by
  decide +kernel

theorem seen (h : Call x a) : (sign a).fires x := by
  have e (k : Nat) (l : k<9) : x (a+↑k)=(376:Nat).testBit k := by
    rw [←Center.word_bit x a l,h.2]
  rintro ⟨k,u⟩
  change k<5 at u
  change x (a+4+↑k)=_
  rw [show a+4+↑k=a+↑(4+k:Nat) by omega,e _ (by omega)]
  match k with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | _+5 => omega

private theorem pieces (h : (sign a).fires x) :
    x (a+4)=true ∧ word x (a+5) 4=11 := by
  have d (i : Nat) (u : i<5) : x (a+↑(4+i:Nat))=[true,true,true,false,true][i] := by
    rw [show a+↑(4+i:Nat)=a+4+↑i by omega]
    exact h ⟨i,u⟩
  constructor
  · exact d 0 (by decide)
  rw [word,word,word,word,word,
    show a+5+1+1+1=a+↑(4+4:Nat) by omega,d 4 (by decide),
    show a+5+1+1=a+↑(4+3:Nat) by omega,d 3 (by decide),
    show a+5+1=a+↑(4+2:Nat) by omega,d 2 (by decide),
    show a+5=a+↑(4+1:Nat) by omega,d 1 (by decide)]
  rfl

private theorem omitted (u z : Nat) (l : u<11) (p : bit (51+39*↑u)=true)
    (y : z<2048) (m : z%16=11) : (Queue.Flare.Port.hold u).testBit z=false := by
  have q : 16*(z/16)+11=z := by omega
  have g : (Queue.Flare.Port.hold u).testBit (16*(z/16)+11)=false :=
    exclusion ⟨u,l⟩ p ⟨z/16,by omega⟩
  rwa [q] at g

theorem absent (h : Waiting x a) (u : Nat) (l : u<11) :
    ¬(sign a).fires (run x u) := by
  intro v
  obtain ⟨p,q⟩ := pieces v
  have b := h.mid u (by omega)
  rw [b.1 _ (by omega),show 52+39*↑u+(a+4-(a+5))=51+39*↑u by omega] at p
  have m : word (run x u) (a+5) 11%16=11 :=
    (Queue.Flare.Port.shrink (run x u) (a+5) 11 4 (by decide)).trans q
  have r := omitted u (word (run x u) (a+5) 11) l p (short _ _ 11) m
  exact Bool.false_ne_true (r.symm.trans b.2)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Early
