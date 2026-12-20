import Rule30.LampStopMeterCompareBoard

/-!
Two infinite records can be compared by watching one stationary
site from tick zero. The first eight-tick word decides which stream
is lexicographically larger. If no position differs, neither word
ever appears. The board never needs the differing position.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

namespace Field.Machine.Finite.Beacon.Compare
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {x : Tape} {a b c : Bool} {k n m i d : Nat} {p q : Bits}

def Mismatch (p q : Bits) (k : Nat) := p k≠q k ∧ ∀j<k,p j=q j
def date (k : Nat) (c : Bool) := 95+120*k+10*c.toNat

theorem transmit (h : ∀j<k,p j=q j) (l : n+edge k=d) (hn : 2≤n)
    (f : Running (line (board p q) d) n i c) :
    Running (line (board p q) d) (n+76*k) (i+4*k) c := by
  induction k generalizing n i with
  | zero => exact f
  | succ k ih =>
    have g := plate p q (k:=k) (n:=n) (d:=d) (by unfold edge at *;omega)
    rw [h k (by omega)] at g
    have m := skip hn f g
    rw [show n+76*(k+1)=n+76+76*k by omega,show i+4*(k+1)=i+4+4*k by omega]
    exact ih (fun _ z => h _ (by omega)) (by unfold edge at *;omega) (by omega) m

theorem arrives (h : Mismatch p q k) (d : Nat) :
    ∃n : Nat,d≤n ∧ 2≤n ∧ Running (line (board p q) (n+20)) n (2+4*k) (p k) := by
  let z := d+2+76+76*k
  have y := plate p q (k:=k) (n:=d+2) (d:=z+20) (by unfold edge z;omega)
  have g := launch h.1 y
  exact ⟨z,by unfold z;omega,by unfold z;omega,
    transmit h.2 (by unfold edge z;omega) (by omega) g⟩

theorem report (h : Mismatch p q k) :
    First (board p q) (date k (p k)) (p k) := by
  have g := recognize (west p q) (arrives h)
  rwa [show due 5 (2+4*k) (p k)-7=date k (p k) by unfold date due;omega] at g

def toggle (p : Bits) (k : Nat) : Bits := fun j => if j=k then !p j else p j

theorem silent (p : Bits) (t : Nat) (c : Bool) : ¬Signal (board p p) t c := by
  apply silence _ t c
  intro u
  have z : Mismatch p (toggle p u) u := by
    constructor
    · simp [toggle]
    intro j l
    simp [toggle,show j≠u by omega]
  refine ⟨_,_,_,?_,?_,report z⟩
  · intro j l
    exact common (k:=u) (fun v e => ⟨rfl,z.2 _ e⟩) j (by unfold edge;omega)
  unfold date
  omega

theorem mismatch (p q : Bits) (h : p≠q) : ∃k,Mismatch p q k := by
  apply Classical.byContradiction
  intro u
  apply h
  funext j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    exact Classical.byContradiction (fun e => u ⟨j,e,ih⟩)

theorem different (p q : Bits) :
    (∃t c,Signal (board p q) t c) ↔ p≠q := by
  constructor
  · rintro ⟨t,c,g⟩ rfl
    exact silent _ _ _ g
  intro h
  obtain ⟨k,z⟩ := mismatch p q h
  exact ⟨_,_,(report z).1⟩

theorem firstWord (p q : Bits) (t : Nat) (c : Bool) :
    First (board p q) t c ↔ ∃k,Mismatch p q k ∧ t=date k (p k) ∧ c=p k := by
  constructor
  · intro h
    obtain ⟨k,z⟩ := mismatch p q ((different p q).mp ⟨_,_,h.1⟩)
    exact ⟨k,z,(unique (report z) _ _).mp h⟩
  rintro ⟨k,z,rfl,rfl⟩
  exact report z

end Field.Machine.Finite.Beacon.Compare

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
