import Rule30.TrackPairReadShift
import Rule30.TrackFlagWalkReader

/-! The identical inputs, positions and listener on a right shift.
All readings vanish after a computable cutoff on every finite patch.
The actual three-cell reader immediately stops reporting then. -/
namespace Rule30.TrackPairRead.Shift
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Walk
open TrackFlag.Walk.Reader
set_option Elab.async false
set_option maxHeartbeats 1300000

def tap (x : Row) (s : Nat → Int) (r : Nat) (t : Nat) (i : Fin r) :=
  x (s t-↑t+↑i.val)

theorem rightShift {s : Nat → Int} {x : Row} {r n m : Nat} {z : Int}
    (d : Machine (Fin r → Bool) m) (l : ∀i,i<z → x i=false)
    (b : ∀t,n≤t → s t-↑t+↑r≤z) :
    asks d (tap x s r) n=true ↔ ∃t,Shift.hit d (tap x s r) t=true := by
  apply answer (a:=fun _ => false)
  intro t h
  funext i
  exact l _ (by have := b t h;have := i.isLt;omega)

def passive (p : CTS.Program) (x : Row) (t : Nat) : Triple :=
  let i := address p t-↑t
  ⟨x i,x (i+1),x (i+2)⟩

def limit (p : CTS.Program) (w : Word) :=
  edge p (Queue.stamp p w+1)

theorem left {p : CTS.Program} {w : Word} {t : Nat} (h : limit p w≤t) :
    address p t-↑t+3≤Queue.start p w := by
  have b := leaves p (Queue.stamp p w) t h
  rw [addressCorrect,Queue.start]
  unfold TrackFlag.Walk.ray depth duration at b
  omega

theorem gone {p : CTS.Program} {w : Word} {t : Nat} (h : limit p w≤t) :
    passive p ((Queue.code p).row w) t=⟨false,false,false⟩ := by
  have a := left h
  simp only [passive,Queue.encoded]
  rw [Queue.outside _ _ _ (.inl (by omega)),Queue.outside _ _ _ (.inl (by omega)),
    Queue.outside _ _ _ (.inl (by omega))]

theorem silent {p : CTS.Program} {w : Word} {t : Nat} (h : limit p w≤t) :
    Reader.hit (passive p ((Queue.code p).row w)) t=false := by
  rw [Reader.hit,gone h]
  cases stateEq : Reader.state (passive p ((Queue.code p).row w)) t <;> simp [transition]

theorem decideShift {m : Nat} (d : Machine (Fin 3 → Bool) m) (p : CTS.Program) (w : Word) :
    let f := tap ((Queue.code p).row w) (address p) 3
    asks d f (limit p w)=true ↔ ∃t,Shift.hit d f t=true := by
  apply rightShift (z:=Queue.start p w)
  · intro i g
    rw [Queue.encoded,Queue.outside _ _ _ (.inl g)]
  exact fun _ h => left h

end Rule30.TrackPairRead.Shift
