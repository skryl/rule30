import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadDrive

/-! A moving-frame certificate for a fixed three-way receiver.
When comparing an actual two-bit delay with a possible one, their
difference can have five values. All five tracks can be validated
together by reusing the existing neutral pad factorization. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 3200
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile.Triple
open Rearm (West)
attribute [local irreducible] Rule30.run

variable {x y : Row} {m n i j r u z p t : Nat} {v : Trace}

def launch : Nat :=
  0x3d9cac17c1b39582f83672b05f07107ff239b1f89f47363f13e8e6c7e27d1cd8fc4fa39b1f89f9e0249bcd1e4f0979a3c9e12f34793b934fedc32174da7b642e9b4f6c85d373385a4a206f65a2d28decb45a51bd968873e2daf00c8e2f16c191c5e2d83238bc084ea2c8

theorem prepared : advance (Rearm.carrier 5 488) (slice true 715 850)%2^850=launch := by
  decide +kernel

theorem setup (g : Race x y n 0 true) :
    Strip (frame x 488) (n+715) 850 launch := by
  have f : Before x (n+715) 5 488 := g.first.1.prior
  have a := (g.cell.part (i:=715) (m:=850) (by decide)).apply f.seen
  rw [show (Rearm.carrier 5 488).length=488 by simp [Rearm.carrier]] at a
  exact a.residue prepared

def field (p r : Nat) := (p >>> r)%2^12

theorem found (g : Strip x n m p) (l : r+12≤m) (h : Mark.present x (n+r)) :
    field p r=Mark.symbol := by
  suffices field p r=Mark.symbol%2^12 from this
  unfold field
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases c : i<12
  · have a : x (-↑(n+(r+i):Nat))=p.testBit (r+i) := g _ (by omega)
    rw [←Nat.add_assoc] at a
    rw [←a,h i c]
  rw [decide_eq_false c,Bool.false_and,Bool.false_and]

def blank (p r : Nat) : Bool :=
  decide (∀j : Fin 5,field p (r+29*j.val)≠Mark.symbol)

def clear : Nat → Trace → Nat → Nat → Bool
  | 0,_,_,_ => true
  | _+1,[],_,_ => false
  | t+1,q::w,p,r => blank p r && clear t w (Rings.next q p) (r+1)

theorem excludes (a : clear t v p r=true) (s : Strip x n m p) (d : Shows x n v)
    (b : u<t) (e : j≤4) (l : r+u+29*j+12≤m) :
    ¬Mark.present (frame x u) (n+(r+u+29*j)) := by
  induction t generalizing x v p u r with
  | zero => omega
  | succ t ih =>
    cases v with
    | nil => simp [clear] at a
    | cons q w =>
      rw [clear,Bool.and_eq_true,blank,decide_eq_true_eq] at a
      cases u with
      | zero =>
        rw [Ruler.origin,Nat.add_zero]
        exact fun h => a.1 ⟨j,by omega⟩ (found s l h)
      | succ u =>
        have g : Shows (frame x 1) n w := by
          intro i h
          have f := d (i+1) (by simp;omega)
          rw [List.getElem_cons_succ] at f
          rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,Nat.add_comm]
          exact f
        have f := ih a.2 (s.step (d 0 (by simp))) g (u:=u) (by omega) (by omega)
        rw [←Ruler.add,Nat.add_comm 1 u,show r+1+u=r+(u+1) by omega] at f
        exact f

structure Segment (i z r t : Nat) : Prop where
  idx : i<split1.length
  reach : Checkpoint.span split1 i=z
  size : 2≤z ∧ z≤715
  start : z≤188+r
  duration : r≤(Checkpoint.seen split1 i).length
  ok : clear t ((Checkpoint.seen split1 i).drop r)
    (advance ((Checkpoint.seen split1 i).take r) (launch >>> z)) (188+r-z)=true

theorem segment (g : Race x y n 0 true) (s : Segment i z r t)
    (l : 488+r≤u) (e : u<488+r+t) (a : u≤1019) (b : j≤4) :
    ¬Mark.present (frame x u) (n+(415+u+29*j)) := by
  have d := g.old.packed g.cell.pads.1
  have h := Rim.amplify (i:=0) (r:=1) g.space g.old.active ⟨d.1,trivial⟩ (by decide)
  rw [←Ruler.add,show 29*0+488*1=488 by decide,Nat.mul_one] at h
  have c := Checkpoint.shorter Rim.ok1 s.idx
  rw [s.reach] at c
  have a₀ : Strip (frame x 488) (n+715) z (Carrier29.start false) := by
    have w := ((setup g).take (z:=715) (by decide)).residue (z:=Carrier29.start false) (by decide)
    exact w.take s.size.2
  have d₀ := a₀.piece (by omega) h ⟨_,c⟩
  have first : Shows (frame x 488) (n+715+z) ((Checkpoint.seen split1 i).take r) := by
    intro k f
    rw [List.getElem_take]
    exact d₀ k (by rw [List.length_take] at f;omega)
  have rest : Shows (frame (frame x 488) r) (n+715+z) ((Checkpoint.seen split1 i).drop r) := by
    intro k f
    rw [List.getElem_drop,Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
    exact d₀ _ (by rw [List.length_drop] at f;omega)
  have k := s.start
  have m := s.size
  have y₀ := ((setup g).drop (z:=z) (by omega)).apply first
  rw [List.length_take,Nat.min_eq_left s.duration] at y₀
  have f := excludes s.ok y₀ rest (u:=u-(488+r)) (by omega) b (by omega)
  rw [←Ruler.add,←Ruler.add,show 488+(r+(u-(488+r)))=u by omega,
    show n+715+z+(188+r-z+(u-(488+r))+29*j)=n+(415+u+29*j) by omega] at f
  exact f

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile.Triple
end Rule30.LampStop.Carrier29.Rim
