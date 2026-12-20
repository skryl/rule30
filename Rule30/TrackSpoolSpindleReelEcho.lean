import Rule30.TrackSpoolSpindleReelPrior

/-!
The next write epoch consumes the generated high-phase result on the
same board. It uses the recovered carriers even in the short branch.
No physical Z locations are looked up by rank or rewritten by a reader.
The acceptance mask is left open for the following read epoch.
-/
namespace Rule30.TrackSpool.Spindle.Reel
open HiddenTile.Ivy.Fifo (Word)
open Pass (depth printed select)
open Ruler (frame)
open DoubleRelay.Bobbin
open Burst (Symbol odd)
set_option maxHeartbeats 4500000
set_option maxRecDepth 3500

abbrev Mask := Nat → Nat → Bool

def pulse (e : Bool) (c : Symbol) (b : Bool) : Op := (if e then some c else none,b)
def bits (e : Bool) (f : Nat → Bool) : Word → Nat → List Op
  | [],_ => []
  | b::bs,r => pulse e (some b) (f r)::bits e f bs (r+1)

def copy (e : Bool) (f : Nat → Bool) (P : Word) :=
  pulse e none (f 0)::bits e f P 1

theorem count (e : Bool) (f : Nat → Bool) (P : Word) (r : Nat) :
    (bits e f P r).length=P.length := by
  induction P generalizing r with
  | nil => rfl
  | cons a w ih => rw [bits,List.length_cons,ih,List.length_cons]

def echo (P : Word) (n : Nat) (f : Mask) : Plan where
  width := P.length+1
  ops := fun i => copy (odd i n) (f i) P
  size := fun i => by rw [copy,List.length_cons,count]

def generated (P : Word) (n : Nat) (w : Word) :=
  (Burst.took n 0 w).flatMap (Track.emit P)
def fresh (P : Word) (x : Row) (n m i : Nat) :=
  ys (frame x (advance n (P.length+1))) (start (atLane P n m i) n (P.length+1)) m
def echoed (P : Word) (x : Row) (n c : Nat) : Switch.Config P :=
  ⟨Weave.slot (phaseZ P x n (P.length+1) c),gather (fresh P x n (P.length+1)) 0 c⟩

theorem bitsY (a : Symbol) (e : Bool) (f : Nat → Bool) (P : Word) (r : Nat) :
    (bits e f P r).flatMap (y a)=
      if a=some true ∧ e then P.flatMap output else [] := by
  induction P generalizing r with
  | nil => simp [bits]
  | cons b w ih =>
    rw [bits,List.flatMap_cons,ih]
    cases a with
    | none => cases e <;> rfl
    | some d => cases d <;> cases e <;> rfl

theorem copyY (a : Symbol) (e : Bool) (f : Nat → Bool) (P : Word) :
    (copy e f P).flatMap (y a)=
      printed (fun b => (Track.emit P b).flatMap output) (Burst.accept a e) := by
  rw [copy,List.flatMap_cons,bitsY]
  cases a with
  | none => cases e <;> rfl
  | some d =>
    cases d <;> cases e <;> simp [printed,Burst.accept,Track.emit,pulse,y,claim,Burst.emit]

variable {P w : Word} {D : Plan} {x : Row} {n i k : Nat} {f : Mask}

theorem Bank.generated (h : Bank x P n D w) :
    (middle P x n D.width w.length).tape=Weave.input (Reel.generated P n w) := by
  change gather (highZ P x n D.width) 0 w.length=_
  rw [h.read,Reel.generated,Weave.input,List.flatMap_assoc]
  rfl

theorem Bank.reread (h : Bank x P n (echo P n f) w) :
    (echoed P x n w.length).tape=(Reel.generated P n w).flatMap output := by
  change gather (fresh P x n (echo P n f).width) 0 w.length=_
  rw [Reel.generated,List.flatMap_assoc]
  apply selectedGather
  intro r b g
  rw [Nat.zero_add,fresh]
  have a := (h.get g).after
  have q := (Loaded.run (u:=(echo P n f).ops r) (v:=[]) (by rw [List.append_nil];exact a)).1
  rw [(echo P n f).size] at q
  exact q.trans (copyY ..)

theorem Bank.result (h : Bank x P (depth w) D w) (l : w.length%2^(k+2)=2^k) :
    Reel.generated P (depth w) w=Track.Select P w k := by
  have q := h.generated
  rw [h.selected l] at q
  change Weave.input (Track.Select P w k)=_ at q
  exact (Switch.Command.recover _).symm.trans
    ((congrArg Switch.Command.unpack q.symm).trans (Switch.Command.recover _))

theorem Bank.successor (h : Bank x P (depth w) (echo P (depth w) f) w)
    (l : w.length%2^(k+2)=2^k) :
    let c := Switch.source P w
    let r := Burst.limit w+1
    echoed P x (depth w) w.length=iterateSource CTS.next c (Code.elapsed c r) := by
  have q := h.reread
  rw [h.result l] at q
  have e : (echoed P x (depth w) w.length).phase=Weave.slot false :=
    congrArg (fun v : Switch.Config P => v.phase) (h.selected l)
  have t := Switch.epoch P w (k+2) true
  rw [Switch.round,Track.selected _ _ _ l,Bool.toNat_true] at t
  have r : Burst.limit w=2*(k+2) := by
    rw [Burst.limit,depth,Switch.Command.exactDepth l]
    omega
  dsimp only
  rw [Code.source,r,t]
  change _ = (⟨Weave.slot false,payload P (Track.Select P w k)⟩ : Switch.Config P)
  rw [Spindle.records,←q,←e]

end Rule30.TrackSpool.Spindle.Reel
