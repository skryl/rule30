import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairOffsetPositive

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The receiver occupies 122 rays and accepts both command values with every prior state at a common tick, preserving all following stock.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Offset
open Link

variable {x s : Tape} {n : Nat} {b : Bool} {i : Fin 4}

namespace Positive

private theorem p69 : Works (digits "21222021") (digits "21221") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p70 : Works (digits "21221") (digits "20020202") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem p71 : Works (digits "212201") (digits "0212") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p72 : Works (digits "0212") (digits "1222") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem p73 : Works (digits "21212121") (digits "20212121") [false] 1 := by
  apply Field.single
  decide +kernel

def target : Bool → Mode → Bits
  | true,_ => (false,false)
  | false,0 => (true,true)
  | false,1 => (false,true)
  | false,2 => (true,false)
  | false,_ => (false,false)

private theorem reset (i : Mode) : mark true i=digits "21222021" := by
  decide +revert +kernel

theorem collect (b : Bool) (i : Mode) : Works (mark b i) (label (target b i)) bridge 5 := by
  intro x s n
  cases b
  case true =>
    rw [reset]
    exact p69.follow (p70.follow (Link.e19.follow
      (Link.e39.follow (Link.e6.follow Link.e26))))
  case false =>
    have h := (show ∀j : Mode,j=0 ∨ j=1 ∨ j=2 ∨ j=3 by decide) i
    rcases h with rfl|rfl|rfl|rfl
    · exact p71.follow (p72.follow (Link.e6.follow
      (Link.e26.follow (Link.e16.follow Link.e37))))
    · exact p73.follow (Link.e62.follow (Link.e34.follow
      (Link.e19.follow (Link.e39.follow Link.e6))))
    · exact Link.e41.follow (Link.e57.follow (Link.e35.follow
      (Link.e2.follow (Link.e26.follow Link.e17))))
    · exact p69.follow (p70.follow (Link.e19.follow
      (Link.e39.follow (Link.e6.follow Link.e26))))

def load (s : Tape) := head (prefixTape bridge (reserve 5 s))

theorem drive (hn : 2≤n) (h : State x n b i) (d : drop x n=load s) :
    Mark (steps x 83) (n+122) (label (target b i)) ∧ drop (steps x 83) (n+122)=s := by
  obtain ⟨m,e⟩ := classify (s:=prefixTape bridge (reserve 5 s)) hn h d
  obtain ⟨q,f⟩ := packet (collect b i) (by omega) m e
  rw [show 83=23+60 by rfl,steps_add]
  refine ⟨f,?_⟩
  have y : drop (steps x 23) (n+122)=reserve 5 s := endStock e
  have v : trace (steps (steps x 23) 60) (n+122) 60=stack 5 := q
  rw [Repeat.before,v,y,reserve,Repeat.packed]

def inverse : Bits → Mode
  | (true,true) => 0
  | (false,true) => 1
  | (true,false) => 2
  | (false,false) => 3

theorem recovered (b : Bool) (i : Mode) :
    inverse (target b i)=if b then 3 else i := by decide +revert +kernel

def cleanup (p : Phase) : Table := fun q => encode (next p false (inverse q))

theorem selection (p : Phase) (b : Bool) (i : Mode) :
    cleanup p (target b i)=encode (next p b i) := by decide +revert +kernel

def command (p : Phase) (s : Tape) := load (Pair.instruction (cleanup p) s)

theorem step (p : Phase) (hn : 2≤n) (h : State x n b i) (d : drop x n=command p s) :
    Mark (steps x 587) (n+869) (label (encode (next p b i))) ∧ drop (steps x 587) (n+869)=s := by
  rw [command] at d
  obtain ⟨m,e⟩ := drive hn h d
  obtain ⟨_,u,w⟩ := advance (cleanup p) (by omega) m e
  rw [selection,←steps_add] at u
  rw [←steps_add] at w
  exact ⟨u,w⟩

end Positive

end Offset

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
