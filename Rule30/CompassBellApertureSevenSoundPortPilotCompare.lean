import Rule30.CompassBellApertureSevenSoundPortPilotDigits
import Rule30.CompassRingColorUpper
import Rule30.CompassTriadFinite

/-! The decision language remains nonregular with any fixed number
of complete comparisons guaranteed to agree first. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot.Twins
open Compass.Pulse (Word)
open Compass.Ring.Peak.Color (regular)
open Watched.Control.Seven.Edge

def pair (h m n : Nat) := tape (2^h*m) (2^h*n)

theorem halves (m n : Nat) : Reads 0 (tape (2*m) (2*n)) 0 (tape m n) := by
  have a := equal (2*m) (2*n) (by omega)
  rwa [show 2*m/2=m by omega,show 2*n/2=n by omega] at a

theorem passes (h m n : Nat) :
    result (pair h m n) h=(0,tape m n) := by
  rw [pair,cut]
  induction h with
  | zero => simp [atDepth,runFrom,iterateSource]
  | succ h ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc,atDepth,advance (halves _ _)]
    exact ih

theorem earlier (m n h k : Nat) : result (pair (k+h) m n) k=(0,pair h m n) := by
  have e := passes k (2^h*m) (2^h*n)
  rwa [show pair k (2^h*m) (2^h*n)=pair (k+h) m n by
    rw [pair,pair,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc]] at e

theorem writes (m n h k : Nat) :
    let w := pair (k+h) m n
    let i := index program k w
    (endAt program k w).tape=pair h m n ∧
    index program (k+1) w=i+6*(2^h*m+2^h*n+2) := by
  have a : (endAt program k (pair (k+h) m n)).tape=pair h m n :=
    congrArg Prod.snd (earlier m n h k)
  dsimp only
  refine ⟨a,?_⟩
  have e := countStep program (pair (k+h) m n) k
  change index program (k+1) _=index program k _+
    (endAt program k (pair (k+h) m n)).tape.length at e
  rw [a,show (pair h m n).length=6*(2^h*m+2^h*n+2) from size _ _] at e
  exact e

theorem separate (h : Nat) {L : Word → Prop}
    (labels : ∀m n,L (pair h m n) ↔ m≠n) : ¬regular L := by
  rintro ⟨S,⟨count⟩,init,f,flag,ok⟩
  let pos (m : Nat) := (units (2^h*m)++gap).foldl f init
  have q (m n : Nat) :
      flag ((units (2^h*n)++stop).foldl f (pos m))=true ↔ m≠n := by
    rw [show (units (2^h*n)++stop).foldl f (pos m)=(pair h m n).foldl f init
      by simp only [pair,tape,bar,List.foldl_append,pos],ok,labels]
  suffices count.size+1≤count.size by omega
  apply Compass.Triad.numbers (fun i => count.index (pos i)) _ _ (fun _ _ => count.below _)
  intro i j _ _ u
  have e := count.distinct _ _ u
  apply Classical.byContradiction
  intro g
  have b := (q i j).mpr g
  rw [e] at b
  exact (q j j).mp b rfl

theorem source (h m n : Nat) :
    Halts CTS.next CTS.halted (CTS.initial program (pair h m n)) ↔ m≠n := by
  rw [pair,all]
  exact ⟨fun f g => f (congrArg (2^h*·) g),fun f g => f (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos h) g)⟩

theorem alarm (s h m n : Nat) :
    Sound.Failed (boardOf s (pair h m n)) ↔ m≠n := by
  rw [pair,decideAll]
  exact source h m n

theorem nonregular :
    ¬regular (fun w => Halts CTS.next CTS.halted (CTS.initial program w)) :=
  separate 0 (source 0)

theorem physical (s : Nat) : ¬regular (fun w => Sound.Failed (boardOf s w)) :=
  separate 0 (alarm s 0)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot.Twins
