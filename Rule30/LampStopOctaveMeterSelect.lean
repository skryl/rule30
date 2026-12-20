import Rule30.LampStopOctaveMeterSigned
import Rule30.GridRevisitPhaseDelayLatchSelect

/-!
A Latch query loads an arbitrary initial nonnegative integer. The
earliest requested slot k in a bank of size N supplies the high part
N−1−k. Its literal data cell supplies the low bit. The same western
installation accepts every initial value and the absent case.
-/
namespace Rule30.LampStop.Octave.Meter
open HiddenFollow.Pair (Bits replace)
open HiddenTile.Restart (Past)
open HiddenTile.Relay (put)
open Grid.Revisit.PhaseCounter.Delay
open Latch (First)
open Latch.Select (probe)

def capacity (N : Nat) := 2*N-1
def number (N k : Nat) (d : Bool) := 2*(N-1-k)+d.toNat
def bank (N : Nat) (q w : Bits) (u : List Job) :=
  Latch.Select.launch (origin 742 u.length) (plate 742 (capacity N) u) q w
def finite (N : Nat) (q w : Bits) := ∀k,N≤k → q k=false ∧ w k=false

variable {N k : Nat} {q w : Bits}

theorem partition (N k : Nat) (d : Bool) (l : k<N) :
    number N k d≤capacity N ∧ capacity N-number N k d=2*k+(!d).toNat := by
  cases d <;> simp [number,capacity] <;> omega

theorem represent (N X : Nat) (l : X<2*N) :
    N-1-X/2<N ∧ number N (N-1-X/2) (decide (X%2=1))=X := by
  unfold number
  by_cases h : X%2=1
  · rw [decide_eq_true h,Bool.toNat_true]
    omega
  rw [decide_eq_false h,Bool.toNat_false]
  omega

theorem prepared (N : Nat) (q w : Bits) (u : List Job) :
    Prepared (bank N q w u) 742 (capacity N) u := Latch.Select.west _ _ _ _

theorem selected (w : Bits) (u : List Job) (a : First q k) (l : k<N) :
    Ready (bank N q w u) 742 (capacity N) (number N k (w k)) u := by
  obtain ⟨b,c⟩ := partition N k (w k) l
  refine ⟨?_,prepared _ _ _ _,b,by decide⟩
  rw [arrival,c]
  exact Latch.Select.active _ _ w a

theorem absent (N : Nat) (w : Bits) (u : List Job) (a : ∀i,q i=false) (t : Nat) :
    ¬detector.fires (run (bank N q w u) t) :=
  idle (prepared _ _ _ _) (by decide) (Latch.Select.absent _ _ _ a) t

theorem exterior (h : finite N q w) (u : List Job) :
    Past (bank N q w u) (-519-4*↑(last 742 (capacity N) u.length)) ∧
    ∀r,origin 742 u.length+764+7020*↑N≤r →
      bank N q w u r=Latch.Select.stock (r-(origin 742 u.length+764)) := by
  refine ⟨?_,Latch.Select.east _ _ _ _ _ h⟩
  intro r l
  have e := alignment 742 (capacity N) u
  have p : Past Watch.wall (-519) := fun _ _ => rfl
  have g := p.underneath (Int.le_refl _)
    (Grid.Revisit.PhaseCounter.Dock.tone (24+HiddenFollow.Phase.Wander.shift
      (layout (capacity N) u)+13)) (last 742 (capacity N) u.length)
  rw [prepared N q w u r (by omega),plate,HiddenFollow.Phase.Tally.untouched _ _ _ _ _ (.inl
    (by rw [(HiddenFollow.Phase.Wander.sizes _).2.2];omega))]
  exact g _ l

theorem pick (q : Bits) (N : Nat) : (∃k,k<N ∧ First q k) ∨ ∀k,k<N → q k=false := by
  induction N with
  | zero => exact .inr (fun _ h => by omega)
  | succ n ih =>
    rcases ih with ⟨k,l,a⟩ | a
    · exact .inl ⟨k,by omega,a⟩
    cases e : q n
    · exact .inr (fun k l => by
        by_cases p : k=n
        · rwa [p]
        exact a k (by omega))
    exact .inl ⟨n,by omega,e,a⟩

theorem alarm (h : finite N q w) (u : List Job) :
    detector.eventually (bank N q w u) ↔
    ∃k,k<N ∧ First q k ∧ 0<register (number N k (w k)) u := by
  constructor
  · intro hit
    rcases pick q N with ⟨k,l,a⟩ | a
    · exact ⟨k,l,a,(selected w u a l).test.mp hit⟩
    have z (k : Nat) : q k=false := by
      by_cases b : k<N
      · exact a _ b
      exact (h k (by omega)).1
    exact False.elim (absent N w u z _ hit.choose_spec)
  rintro ⟨k,l,a,g⟩
  exact (selected w u a l).test.mpr g

theorem input (w : Bits) (u : List Job) (a : First q k) (l : k<N) :
    let x := bank N q w u
    let i := probe (origin 742 u.length) k
    x i=w k ∧ ∀d,detector.eventually (put x i d) ↔ 0<register (number N k d) u := by
  refine ⟨Latch.Select.raw _ _ _ _ _,?_⟩
  intro d
  dsimp only [bank]
  rw [Latch.Select.edit]
  have g := (selected (replace w k d) u a l).test
  rw [show replace w k d k=d by simp [replace]] at g
  exact g

theorem sensitive (w : Bits) (u : List Job) (a : First q k) (l : k<N)
    (r : register (number N k false) u=0) (d : Bool) :
    detector.eventually (put (bank N q w u) (probe (origin 742 u.length) k) d) ↔ d=true := by
  rw [(input w u a l).2 d]
  unfold register number at *
  cases d <;> simp at * <;> omega

end Rule30.LampStop.Octave.Meter
