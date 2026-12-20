import Rule30.BobbinLogicTailBoundaryFourReplay

/-! One raw site chooses between a reversible two-bit transformation
and a constant reset. Both settings preserve exactly the same suffix.
An eighteen-ray header takes the two values 0x5624 and 0x5625. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

namespace Field.Pair.BoundaryPin
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n : Nat} {p : Bits}

def head (b : Bool) : Nat := 0x5624+b.toNat
def prior := (digits "012201220122012").reverse
def bridge := parse "1110000"
def route (b : Bool) (p : Bits) : Bits := if b then (true,true) else p

def mark : Bits → Trace
  | (true,true) => digits "2012"
  | (false,true) => digits "202020202"
  | (false,false) => digits "212002"
  | (true,false) => digits "1212"

def provisional : Bits → Bits
  | (true,true) => (false,false)
  | (false,true) => (false,true)
  | (false,false) => (true,false)
  | (true,false) => (true,true)

def gain (p : Bits) := if p=(false,false) then 7 else 6

theorem launch (b : Bool) (p : Bits) :
    examine 16 (head b) [] (label p) (prior.reverse++mark (route b p))=true := by
  obtain ⟨u,v⟩ := p
  cases b <;> cases u <;> cases v <;> decide +kernel

private theorem edge0 : Works (digits "2012") (digits "20020") [true] 1 := by
  apply Field.single; decide +kernel

private theorem edge1 : Works (digits "202020202") (digits "2002121221") [true] 1 := by
  apply Field.single; decide +kernel

private theorem edge2 : Works (digits "2002121221") (digits "2002122001") [true] 1 := by
  apply Field.single; decide +kernel

private theorem edge3 : Works (digits "2002122001") (digits "2002122001") [true] 1 := by
  apply Field.single; decide +kernel

private theorem edge4 : Works (digits "212002") (digits "200122012201") [true] 1 := by
  apply Field.single; decide +kernel

private theorem edge5 : Works (digits "200122012201") (digits "2002122012212002") [true] 1 := by
  apply Field.single; decide +kernel

private theorem edge6 : Works (digits "1212") (digits "1222") [true] 1 := by
  apply Field.single; decide +kernel

theorem arrive (p : Bits) : Works (mark p) (label (provisional p)) bridge (gain p) := by
  intro x s n
  obtain ⟨u,v⟩ := p
  cases u <;> cases v
  · exact edge4.follow (edge5.follow
    (Link.e57.follow (Link.e35.follow (Link.e2.follow
    (Link.e26.follow Link.e17)))))
  · exact edge1.follow (edge2.follow
    (edge3.follow (Link.e30.follow (Link.e10.follow
    (Link.e35.follow Link.e2)))))
  · exact edge6.follow (Link.e44.follow
    (Link.e44.follow (Link.e6.follow (Link.e26.follow
    (Link.e16.follow Link.e37)))))
  · exact edge0.follow (Link.e45.follow
    (Link.e46.follow (Link.e10.follow (Link.e35.follow
    (Link.e2.follow Link.e26)))))

def body := bridge ++ Meter.Part.u3.word
def turn (p : Bits) : Bits := (p.1 ^^ p.2,p.2)
def choose (b : Bool) (p : Bits) := turn (route b p)
def load (b : Bool) (s : Tape) :=
  Rec.concat (head b).testBit 18 (Repeat.unscan prior (prefixTape body (reserve 19 s)))

theorem equalize (p : Bits) : Works (mark p) (label (turn p)) body 19 := by
  have h : gain p+Meter.Part.u3.gain (provisional p)=19 := by
    obtain ⟨u,v⟩ := p
    cases u <;> cases v <;> rfl
  have g : Meter.Part.u3.move (provisional p)=turn p := by
    obtain ⟨u,v⟩ := p
    cases u <;> cases v <;> rfl
  rw [←h,←g]
  intro x s n
  exact Works.follow (arrive p) (Meter.Part.correct .u3 (provisional p))

theorem run (b : Bool) (hn : 2≤n) (f : Mark x n (label p)) (d : drop x n=load b s) :
    Mark (steps x 243) (n+368) (label (choose b p)) ∧ drop (steps x 243) (n+368)=s := by
  have h : 4≤(label p).length := by
    obtain ⟨u,v⟩ := p
    cases u <;> cases v <;> decide
  obtain ⟨q,z⟩ := Stage.unpack d
  have e := launch b p
  rw [past_irrelevant h _ _ _ (trace x n 4)] at e
  obtain ⟨r,t⟩ := Live.split (examine_ok hn q rfl f.future e)
  have a : drop (steps x 15) (n+18)=prefixTape body (reserve 19 s) := by
    rw [Repeat.before,show trace (steps x 15) (n+18) 15=prior from r,z,Repeat.packed]
  obtain ⟨v,u⟩ := packet (equalize (route b p)) (by omega) ⟨t⟩ a
  rw [show 243=15+12*19 by decide,steps_add]
  have y : drop (steps x 15) (n+368)=reserve 19 s := endStock a
  have t : trace (steps (steps x 15) (12*19)) (n+368) (12*19)=stack 19 := v
  exact ⟨u,by rw [Repeat.before,t,y,reserve,Repeat.packed]⟩

theorem pin (b : Bool) (s : Tape) (j : Nat) :
    load b s j=if j=0 then b else load false s j := by
  have q : ∀j : Fin 18, (head b).testBit j.val=
      if j.val=0 then b else (head false).testBit j.val := by cases b <;> decide +kernel
  rw [load,load,Rec.concat,Rec.concat]
  by_cases l : j<18
  · rw [if_pos l,if_pos l]
    exact q ⟨j,l⟩
  rw [if_neg l,if_neg l,if_neg (by omega : j≠0)]

end Field.Pair.BoundaryPin

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
