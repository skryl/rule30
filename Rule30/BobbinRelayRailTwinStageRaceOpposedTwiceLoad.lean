import Rule30.BobbinRelayRailTwinStageRaceOpposedTwiceActive
import Rule30.BobbinRelayRailTwinStageRaceOpposedTwiceQuiet
import Rule30.BobbinRelayRailTwinStageRaceOpposedTwiceFront

/-!
The earlier control in physical time tests J=1. Its finite eastern
input is built by a fixed 555 inverse sweeps over the two-gate
layout. This shifts the reference of the 174-ray gate to tick 557.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8000


def source (x : Tape) (n : Nat) :=
  Rec.concat (passes x 555) (far n) (Drain.stock Drain.base)

def start (x : Tape) (n : Nat) := shift (row (source x n)) (far n)

theorem steadyWord : Steady pulse pulse bits 898 := by apply steady <;> decide +kernel

theorem stable : Repeat.unscan pulse tail=tail := by
  rw [tail,Guard.Stable.preserve steadyWord,Drain.stable]

variable {x y : Tape} {n i j : Nat} {a b : Bool}

theorem convert (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) :
    Bridge.Live (steps x 122) (n+1072) (Keep.result i j+40)
      (j+14+(j==0).toNat) (j==0) ∧
    drop (steps x 122) (n+1072)=Drain.base := by
  obtain ⟨v,t⟩ := Keep.both hn p h d
  obtain ⟨w,g⟩ := Stage.unpack t
  have z := advance (by omega) v.forward w
  refine ⟨⟨?_,AndWave.exactFront z,z.mark⟩,g⟩
  have f := v.backward
  cases e : (j==0) <;> rw [e] at f
  · exact passActive f w
  exact passQuiet f w

theorem align (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) :
    Bridge.Live (passes x 553) (far n) (amount i j) (j-1) (j==0) := by
  obtain ⟨v,g⟩ := convert hn p h d
  have l : 15≤j+14+(j==0).toNat := by cases j <;> simp [Bool.toNat] <;> omega
  have z := (Bridge.run (by omega) v g l).1
  have time : passes (steps x 122) (45*15)=passes x 553 := by
    rw [show (45:Nat)*15=122+553 by decide,passes_add,reverse_cancel]
  rw [time,show j+14+(j==0).toNat-15=j-1 by cases j <;> simp [Bool.toNat] <;> omega] at z
  exact z

theorem transport (hn : 2≤n) (e : ∀t<n,x t=y t) (h : Bridge.Live x n i j b) :
    Bridge.Live y n i j b := by
  have q (u d : Nat) : trace (steps y u) n d=trace (steps x u) n d :=
    (Profile.launch (x:=steps y u) (y:=steps x u)
      (fun i h => (through e u i h).symm) d).trans
      (Profile.launch (x:=steps x u) (y:=steps x u) (n:=n) (fun _ _ => rfl) d).symm
  have m := Guard.agree hn h.marker (through e _)
  exact ⟨(q 0 _).trans h.rear,⟨(q _ _).trans h.ahead.1,(future_cons.mp m).1⟩,m⟩

theorem left (x : Tape) (n : Nat) :
    ∀t<far n,steps (source x n) 2 t=passes x 553 t := by
  have e : ∀t<far n,source x n t=passes x (553+2) t := fun _ h => if_pos h
  intro t l
  rw [through e _ _ l,passes_add,cancel]

theorem ready (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) :
    Bridge.Live (steps (source x n) 2) (far n) (amount i j) (j-1) (j==0) :=
  transport (by unfold far;omega) (fun t l => (left x n t l).symm) (align hn p h d)

theorem command (h : Bridge.Live (steps y 2) n i (j-1) (j==0))
    (d : drop y n=Drain.stock Drain.base) :
    drop (steps y 2) n=Drain.port (j != 1) Drain.base := by
  have q := Bridge.root h
  have e : ((j-1==0) && !(j==0))=(j==1) := by
    cases j with
    | zero => rfl
    | succ j => simp
  rw [e] at q
  rw [Repeat.before,q,d]
  cases u : (j==1) <;> simp only [bne,u] <;>
    first | exact Drain.load _ true | exact Drain.load _ false

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice
