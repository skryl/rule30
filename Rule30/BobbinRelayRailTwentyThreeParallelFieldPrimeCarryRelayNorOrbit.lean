import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayNorWalk

/-!
The raw result is exposed twice. Its second exposure is a control cell:
one counterfactual change there is enough to operate the next gate with
the opposite value. All later cells follow ordinary Rule 30 again.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Nor
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {x a s : Tape} {n i j t : Nat} {b d : Bool} {v : Nat → Row} {z : Int}

structure Feedback (v : Nat → Row) (t : Nat) (z : Int) (b d : Bool) : Prop where
  raw : v (t+471) (z-198)=nextBit b d
  signal : Pulse v (t+468) (z-189) ↔ nextBit b d=true
  label : View v (t+528) (z-215) (pattern (branch (!b) d))
  control : v (t+777) (z-325)=nextBit b d

theorem Ready.read (h : Ready x n b a i) (f : Frames v t x) (hz : (t:Int)-↑n=z) :
    v (t+9) (z-1)=b := by
  rw [show z-1=↑(t+9:Nat)-↑(n+10:Nat) by omega,f]
  exact h.bit

theorem Issued.effect (hn : 2≤n) (h : Issued x (n+480) b a i)
    (f : Frames v (t+336) x) (hz : (t:Int)-↑n=z) :
    Feedback v t z b (a i) := by
  have p := Loaded.perform (t:=t+168) (z:=z-72) (n:=n+240) (by omega) h f (by omega)
  have g := Issued.next (by omega) h
  have q := g.read (f.next 432) (by omega : (↑(t+336+432:Nat):Int)-↑(n+480+612:Nat)=z-324)
  rw [show z-324-1=z-325 by omega] at q
  obtain ⟨r,e,l⟩ := p
  rw [show z-72-126=z-198 by omega] at r
  rw [show z-72-117=z-189 by omega] at e
  rw [show z-72-143=z-215 by omega] at l
  exact ⟨r,e,l,q⟩

theorem Issued.execute (hn : 2≤n) (h : Issued x (n+480) b a i)
    (f : Frames v (t+336) x) (hz : (t:Int)-↑n=z) (j : Nat) :
    Feedback v (t+768*j) (z-324*↑j) (acc a i b j) (a (i+j)) := by
  have p := Issued.repeat (by omega) h j
  have g := f.next (768*j)
  rw [show n+480+1092*j=n+1092*j+480 by omega] at p
  rw [show t+336+768*j=t+768*j+336 by omega] at g
  exact Issued.effect (by omega) p g (by omega)

theorem Ready.execute (hn : 2≤n) (h : Ready x n b a i)
    (f : Frames v t x) (hz : (t:Int)-↑n=z) (j : Nat) :
    Feedback v (t+768*j) (z-324*↑j) (acc a i b j) (a (i+j)) :=
  Issued.execute hn (Ready.load hn h) (f.next 336) hz j

/-- The changed alternative may start at any command. Only one cell
is assigned, with no forcing at later visits. -/
theorem diagnostic (hn : 2≤n) (h : Ready (steps x t) n b a i)
    (hz : (t:Int)-↑n=z) (u : Bool) (j : Nat) :
    Feedback (changed (Rule30.run (RingScan.row x)) (t+9) (z-1) u)
      (t+768*j) (z-324*↑j) (acc a i u j) (a (i+j)) := by
  have p := Ready.force hn h u
  have g := (edit x (t+9) n u).next 327
  rw [show (↑(t+9:Nat):Int)-↑(n+10:Nat)=z-1 by omega,
      steps_add x t 9,show t+9+327=t+336 by omega] at g
  exact Issued.execute hn p g hz j

theorem sensitivity (hn : 2≤n) (h : Ready (steps x t) n b a i)
    (hz : (t:Int)-↑n=z) (j : Nat) :
    let v := Rule30.run (RingScan.row x)
    let e := changed v (t+9) (z-1) (!v (t+9) (z-1))
    let T := t+768*j+471
    let w := z-324*↑j-198
    e T w ≠ v T w ↔ ∀k≤j,a (i+k)=false := by
  dsimp only
  rw [h.read (natural x t) hz,(diagnostic hn h hz (!b) j).raw,
    (Ready.execute hn h (natural x t) hz j).raw]
  exact (depends a i b (j+1)).trans (by simp [Nat.lt_succ_iff])

end Field.Pair.Prime.SixPulse.Command.Nor

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
