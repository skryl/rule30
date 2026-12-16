import Rule30.CopperGuardRetryVeto

/-!
Every early packet can be checked on this same orbit by following
the four real moving taps. There is no fixed report from any such
packet. Even after the causal veto the entire earlier history,
including those raw reads and both fresh writes, stays intact.
-/
namespace Rule30.Copper.GuardRetry
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

open Watched (alarm)
open GuardFork (Socket)

def slot (j : Nat) := 4*(5+j)
def line (n i : Nat) :=
  (clock n).tap (i+1)-(socket n).station+↑(tick n false i)
def sample (n i : Nat) :=
  run (initialRow n false) (tick n false i) (line n i)
def gauge (n i : Nat) := sample n i == raw (clock n) i (bias n)

variable (n : Nat)

theorem head (i : Nat) (h : i≤count n) (b : Bool) (w : Word)
    (e : (current false i).tape=b::w) : gauge n i=b := by
  have g := launch n false i h
  have d : (board n false).tap (i+1)=(clock n).tap (i+1) :=
    tap n _ _ (Nat.succ_le_succ h)
  rw [d,moved,e,GuardMarch.phase,←Nat.add_assoc,(clock n).stride,←raw] at g
  rw [gauge,sample,line,g]
  cases b <;> cases raw (clock n) i (bias n) <;> simp [Bool.toNat] <;> omega

theorem nextHead (j : Nat) : (current false (slot j+1)).tape=
    true::true::false::Siren.render (Siren.train j) := by
  have h := train j
  rw [Siren.more] at h
  rw [current,successor,←show current false (slot j)=state program (input false) (slot j) from rfl,
    slot,h]
  rfl

theorem four (j : Nat) (h : j<skips n) :
    let i := slot j
    [gauge n i,gauge n (i+1),gauge n (i+2),gauge n (i+3)]=Siren.flag := by
  have l : slot j+3<count n := by unfold count slot;omega
  obtain ⟨a,b,c⟩ := copied j
  dsimp only
  rw [head n (slot j) (by omega) false (true::true::false::Siren.render (Siren.train j)) a,
    head n (slot j+1) (by omega) true _ (nextHead j),head n (slot j+2) (by omega) true _ b,
    head n (slot j+3) (by omega) false _ c]
  rfl

theorem missed (j : Nat) (h : j<skips n) :
    let i := slot j
    let w := Siren.render (Siren.train j)
    reads n false i (Siren.flag++w) ∧
    reads n false (i+2) (true::false::(w++Siren.flag)) ∧
    reads n false (i+3) (false::(w++Siren.flag++Siren.flag)) ∧
    [gauge n i,gauge n (i+1),gauge n (i+2),gauge n (i+3)]=Siren.flag ∧
    tick n false (i+3)<(socket n).tick ∧
    ∀ t≤tick n false (i+3), ¬alarm.fires (run (initialRow n false) t) ∧
      edited n false t=run (initialRow n false) t := by
  have l : slot j+3<count n := by unfold count slot;omega
  have k := earlier n false l
  rw [time] at k
  obtain ⟨a,b,c⟩ := copied j
  dsimp only
  refine ⟨?_,?_,?_,four n j h,k,fun t e =>
    ⟨silent _ _ _ (by unfold Socket.due;omega),intact _ _ _ (by omega)⟩⟩
  · rw [slot,←a];exact (advance ..).2.1
  · rw [slot,←b];exact (advance ..).2.1
  rw [slot,←c];exact (advance ..).2.1

theorem arrival :
    reads n false (count n) (Siren.flag++payload n) ∧
    line n (count n)=(socket n).origin ∧
    sample n (count n)=false ∧
    tick n false (count n)=(socket n).tick := by
  have l : line n (count n)=(socket n).origin := by
    rw [line,time]
    change (socket n).ray-(socket n).station+↑(socket n).tick=_
    have := (socket n).position
    have := (socket n).place
    omega
  refine ⟨?_,l,?_,time n⟩
  · rw [←low];exact (advance ..).2.1
  rw [sample,l,time,capture]

end Rule30.Copper.GuardRetry
