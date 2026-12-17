import Rule30.TrackRideInstall

/-! All source letters are free. At length 3·2^d the last
phase-zero input has three letters, and the first phase-four
input has two. It either regenerates 01 or produces a final 0. -/
namespace Rule30.TrackRide
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackGraft (machine table code payload)
set_option Elab.async false
set_option maxRecDepth 4000

def source (w : Word) := CTS.initial (Weave.program table) (Weave.input w)
def pair (d : Nat) (w : Word) := [letter w 0,letter w (index d)]
def out (b : Bool) : Word := if b then [false,true] else [false]
def loop (b : Bool) : Weave.State := if b then (true,[false,true]) else (false,[])

variable {d k : Nat} {w : Word}

theorem start (w : Word) : source w=Weave.start machine.compile (false,w) := rfl

theorem known (v : Word) (i : Nat) (h : i<v.length) : v[i]?=some (letter v i) := by
  rw [letter,List.getElem?_eq_getElem h];rfl

theorem triple (l : w.length=2^d*3) :
    TrackBrake.thin w d=[letter w 0,letter w (2^d),letter w (index d)] := by
  obtain ⟨v,a,e,p⟩ := Track.down payload w d _ l
  have r := Nat.two_pow_pos d
  have m := TrackBrake.down payload l (Nat.le_refl _)
  rw [a,Prod.mk.injEq] at m
  rw [←m.2]
  apply List.ext_getElem?
  intro i
  match i with
  | 0 => rw [p,Nat.mul_zero,known _ _ (by omega)];rfl
  | 1 => rw [p,Nat.mul_one,known _ _ (by omega)];rfl
  | 2 =>
    rw [p,←Nat.pow_succ,known _ _ (by rw [Nat.pow_succ];omega)]
    rfl
  | _+3 => rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp)]

theorem paired (l : w.length=2^d*3) : machine.state (false,w) (d+1)=(true,pair d w) := by
  rw [Weave.Machine.state,TrackGraft.machine,TrackBrake.down _ l (Nat.le_refl _),
    triple l,Track.halve,Track.thin,Track.thin]
  simp [pair]

theorem result (l : w.length=2^d*3) :
    machine.state (false,w) (d+2)=(true,out (letter w (index d))) := by
  rw [Weave.Machine.state,paired l,pair]
  cases letter w (index d) <;> rfl

theorem recurrent (l : w.length=2^d*3) (k : Nat) :
    machine.state (false,w) (d+3+k)=loop (letter w (index d)) := by
  induction k with
  | zero =>
    rw [Nat.add_zero,Weave.Machine.state,result l]
    cases letter w (index d) <;> rfl
  | succ k ih =>
    rw [Nat.add_succ,Weave.Machine.state,ih]
    cases letter w (index d) <;> rfl

theorem halts (l : w.length=2^d*3) :
    Halts CTS.next CTS.halted (source w) ↔ letter w (index d)=false := by
  change Weave.Stops machine.compile (false,w) ↔ _
  rw [Weave.Machine.terminal]
  constructor
  · rintro ⟨n,e⟩
    have sticky (k : Nat) : (machine.state (false,w) (n+k)).2=[] := by
      induction k with
      | zero => exact e
      | succ k ih =>
        rw [Nat.add_succ,Weave.Machine.state,Weave.Machine.turn,ih]
        rfl
    have z := sticky (d+3)
    rw [Nat.add_comm,recurrent l] at z
    cases a : letter w (index d)
    · rfl
    rw [a] at z
    contradiction
  intro h
  exact ⟨d+3+0,by rw [recurrent l,h];rfl⟩

theorem reached {r : Bool} {v : Word}
    (h : machine.state (false,w) k=(r,v)) :
    Code.epoch (source w) (2*k)=Weave.start table (r,v) := by
  rw [start,Weave.at_round,Weave.Machine.simulated,h]
  rfl

theorem high_epoch {v : Word} (h : machine.state (false,w) k=(true,v)) (y : Bool) :
    (Code.epoch (source w) (2*k+y.toNat)).tape=v.flatMap (code y) := by
  cases y
  · rw [Bool.toNat_false,Nat.add_zero,reached h];rfl
  rw [Bool.toNat_true,Code.epoch,reached h,Weave.first]
  exact TrackGraft.middle _

theorem low_epoch (l : w.length=2^d*3) (q : k≤d) (y : Bool) :
    (Code.epoch (source w) (2*k+y.toNat)).tape=
      (TrackBrake.thin w k).flatMap (if y then TrackKiln.Y else TrackKiln.X) := by
  have a := TrackBrake.down payload l q
  cases y
  · rw [Bool.toNat_false,Nat.add_zero,reached a];rfl
  rw [Bool.toNat_true,Code.epoch,reached a,Weave.first]
  exact TrackKiln.middle _ _

end Rule30.TrackRide
