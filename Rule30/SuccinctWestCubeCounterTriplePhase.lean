import Rule30.SuccinctWestCubeCounterTripleLink

/-! A later opportunity to supply the enable signal. On the increment
branch the complete future cone of the target has just two free bits
at this phase. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six.Triple
open Rule30.Grid.Revisit.Majority.Higher.Lever.Sweep
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 13000000
set_option maxRecDepth 15000
attribute [local irreducible] Rule30.run

def phase (up q c : Bool) : Nat :=
  match up,q,c with
  | false, false, false => 0x19b436a99
  | false, false, true => 0x19b436a98
  | false, true, false => 0x19b4378a7
  | false, true, true => 0x19b4378a6
  | true, false, false => 0x19b436d34
  | true, false, true => 0x19b436d35
  | true, true, false => 0x19b437e35
  | true, true, true => 0x19b437e34

theorem atPhase : ∀up q c,∀i : Fin 35,
    bit 256 (rounds 35 initial 8) i.val (index up q c+56)=(phase up q c).testBit i.val := by
  decide +kernel

variable {x : Row} {up q c : Bool}

theorem midway (h : Ready x (-90957) up q c) :
    Transport.View 35 25 (run x 53064) (-37893) (phase up q c) := by
  have a : View 35 x (-90957) 0 initial (index up q c) := by
    constructor
    · intro i l
      rw [h.1 _ l]
      exact (columns up q c ⟨i,l⟩).1
    intro i
    rw [h.2,Transport.supply,pattern,pattern,show (3:Int)+↑(25:Nat)+↑i=28+↑(9*0+i:Nat) by omega]
  have b : ∀up q c,index up q c<8 := by decide
  have l := b up q c
  have z := spin (bridge a l 7 (by decide)) (by omega) 8
  rw [←run_add,show 6968*7+536*8=53064 by decide,
    show (-90957:Int)+↑(6968*7:Nat)+↑(536*8:Nat)= -37893 by decide] at z
  refine ⟨fun i u => (z.1 _ u).symm.trans (atPhase up q c ⟨i,u⟩),fun i => ?_⟩
  rw [z.2,Transport.supply,pattern,pattern,
    show (3:Int)+↑(25:Nat)+↑i=28+↑(9*0+i:Nat) by omega]

def middle (up q c : Bool) := Transport.pulse 35 25 (phase up q c)

theorem probe (h : Ready x (-90957) up q c) (t i : Nat) (l : t≤166) (u : i≤18) :
    run x (53064+t) (-37893+↑t+↑i)=(evolve (middle up q c) t).testBit i := by
  rw [run_add,Transport.probe (midway h) (by decide) _ _ (by omega)]
  rfl

theorem beats (h : Ready x (-90957) up q c) :
    ¬Patch.Break (run x 53228) (-37713) ∧
    (Patch.Break (run x 53229) (-37714) ↔ q=true) ∧
    Patch.read (run x 53230) (-37715)=(q,true) := by
  have a : ∀up q c,
      ((evolve (middle up q c) 164).testBit 16,(evolve (middle up q c) 164).testBit 17)=(true,true) ∧
      ((evolve (middle up q c) 165).testBit 14,(evolve (middle up q c) 165).testBit 15)=(false,false) ∧
      ((evolve (middle up q c) 166).testBit 12,(evolve (middle up q c) 166).testBit 13)=(q,true) :=
    by decide +kernel
  obtain ⟨a1,a2,a3⟩ := a up q c
  have r1 : Patch.read (run x 53228) (-37713)=(true,true) :=
    (Prod.ext (probe h 164 16 (by decide) (by decide)) (probe h 164 17 (by decide) (by decide))).trans a1
  have r2 : Patch.read (run x 53229) (-37714)=(false,false) :=
    (Prod.ext (probe h 165 14 (by decide) (by decide)) (probe h 165 15 (by decide) (by decide))).trans a2
  have r3 : Patch.read (run x 53230) (-37715)=(q,true) :=
    (Prod.ext (probe h 166 12 (by decide) (by decide)) (probe h 166 13 (by decide) (by decide))).trans a3
  rw [Patch.Break,Patch.Break,←run_add,←run_add,show 53228+1=53229 by decide,
    show 53229+1=53230 by decide,show (-37713:Int)-1= -37714 by decide,
    show (-37714:Int)-1= -37715 by decide,r1,r2,r3]
  cases q <;> decide +kernel

theorem support (h : Ready x (-90957) true q c) (i : Nat) (l : i<12) :
    run x 53230 (-37727+↑i)=
      (if i=0 then !c else (evolve (middle true false false) 166).testBit i) := by
  have a : ∀q c,∀i : Fin 12,(evolve (middle true q c) 166).testBit i.val=
      (if i.val=0 then !c else (evolve (middle true false false) 166).testBit i.val) := by
    decide +kernel
  exact (probe h 166 i (by decide) (by omega)).trans (a q c ⟨i,l⟩)

end Rule30.Succinct.West.Wave.Cube.Counter.Six.Triple
