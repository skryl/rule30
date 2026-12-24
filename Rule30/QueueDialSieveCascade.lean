import Rule30.QueueDialSieveHistory

/-! Each transmitted bit is forwarded unchanged or dropped. The
filters see no ternary colors. The reference color stream appears
only in the proof of the delivery schedule. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
open Pulse (Word)
open Gong (release)
open Ripple (layer network wait label Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def send (q : Nat) (f : Stream) : Stream
  | 0 => none
  | t+1 => if gate q (now f t) then f t else none

def net (f : Stream) : Nat → Stream
  | 0 => f
  | q+1 => send q (net f q)

def feed := wire (Ripple.input root)

theorem carries (q t : Nat) (h : layer root q t≠none) :
    gate q (now (row q) t)=
      Ripple.pass q (layer root q t) (Ripple.history (layer root q) t).second := by
  obtain ⟨c,g⟩ : ∃c,layer root q t=some c := by cases e : layer root q t <;> simp_all
  obtain ⟨a,p,rfl,_⟩ := (network q _ _).mp g
  rw [current,Ripple.current (network q),Ripple.memory (network q)]
  apply Bool.eq_iff_iff.mpr
  exact (passes q a p).trans (Ripple.gate q a p).symm

theorem chain (q : Nat) : net feed q=row q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [net,ih]
    funext t
    cases t with
    | zero => rfl
    | succ t =>
      change send q (row q) (t+1)=bit (Ripple.through q (layer root q) (t+1))
      rw [send,Ripple.through]
      by_cases h : layer root q t=none
      · rw [show row q t=none from (gap _).mpr h,h];simp [bit]
      rw [carries _ _ h]
      split <;> rfl

def probe (f : Stream) (s q : Nat) :=
  let a := net f q
  a (6*s+q)≠none ∧ mark q (now a (6*s+q))=true

def find (f : Stream) (s q : Nat) := probe f s q ∧ ∀r<q,¬probe f s r

theorem coincides (s q : Nat) : probe feed s q ↔ Ripple.accepts root s q := by
  dsimp only [probe,Ripple.accepts]
  rw [chain]
  generalize 6*s+q=t
  by_cases h : layer root q t=none
  · rw [show row q t=none from (gap _).mpr h,h]
    simp [Ripple.matchAt,Ripple.tone]
  obtain ⟨c,g⟩ : ∃c,layer root q t=some c := by cases e : layer root q t <;> simp_all
  obtain ⟨a,p,rfl,_⟩ := (network q _ _).mp g
  rw [and_iff_right (show row q (Ripple.date q a)≠none from fun e => h ((gap _).mp e)),current,Ripple.current (network q),
    Ripple.memory (network q)]
  exact (marked q a p).trans (Ripple.mark q a p).symm

theorem search (s q : Nat) : find feed s q ↔ Ripple.search root s q := by
  simp only [find,Ripple.search,coincides]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
