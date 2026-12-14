import Rule30.CountedMachine
import Rule30.WatchCondition

/-!
An intervention is made only on a diagnostic copy. At an arbitrarily
late crossing one physical site carries the gate output. Flipping that
site alone reverses the delivered bit for an arbitrary remaining distance.
-/
namespace Rule30.Counted
open Packet TritLatch Watched.Control.Twelve
open Watched (flip)
open Watched.Gates (Op result)

def signal (j : Int) (n : Nat) (b : Bool) := j+89+↑(12*blocks n b+3)

variable {r y : Row} {j : Int} {w : Nat → Fin 3} {n x m k : Nat}
  {b q a c : Bool} {g : Op}

theorem Staged.changed (h : Staged r j n b x w) :
    Staged (flip r (signal j n b)) j n b (x ^^^ 8) w := by
  constructor
  · intro k i hi
    rw [Watched.flip,if_neg (by rw [offset];unfold signal;omega)]
    exact h.tape k i hi
  · intro i hi
    rw [Watched.flip,if_neg (by unfold signal;omega)]
    exact h.link i hi
  intro i
  by_cases a : i<12*blocks n b
  · rw [Watched.flip,if_neg (by unfold signal;omega),←h.data]
    exact matched (m:=0) (by intro l hl;omega) _ _ a
  obtain ⟨u,rfl⟩ : ∃ u,i=12*blocks n b+u := ⟨i-12*blocks n b,by omega⟩
  rw [Watched.flip,←h.data,←Nat.testBit_shiftRight,←Nat.testBit_shiftRight,extract,extract,
    Nat.testBit_xor,show 8=2^3 by decide,Nat.testBit_two_pow]
  by_cases a : u=3
  · rw [if_pos (by unfold signal;omega)];simp [a]
  rw [if_neg (by unfold signal;omega)]
  simp [a,Ne.symm a]

theorem Staged.read (h : Staged r j n b x w) (tag : Tag x q) : r (signal j n b)=q := by
  rw [signal,←h.data,←Nat.testBit_shiftRight,extract,tag.value]

theorem Staged.later (h : Staged r j (k+n+1) b x w) (gate : Cargo.present x g a c) :
    ∃ z, Staged (run r (60*(k+1))) (j+↑(60*(k+1))) n b z w ∧ Tag z (result g a c) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.zero_add] at h
    exact ⟨_,h.next (Cargo.odd gate),Cargo.computed gate⟩
  | succ k ih =>
    rw [Nat.succ_add] at h
    obtain ⟨z,hz,e⟩ := ih (n:=n+1) h
    rw [Nat.mul_succ,run_add,Int.natCast_add,←Int.add_assoc]
    exact ⟨_,hz.next e.odd,by simpa only [Bool.not_not] using e.step.step⟩

theorem Staged.reverse (h : Staged r j (n+1) b x w) (tag : Tag x q) :
    let changed := flip r (signal j (n+1) b)
    trit.Ready (run changed (time (n+1) b)) (j+time (n+1) b) (decode b (!q)) w := by
  have odd : (x ^^^ 8).testBit 0=true := by rw [Nat.testBit_xor,tag.odd];rfl
  dsimp only
  rw [time_next,run_add,Int.natCast_add,←Int.add_assoc]
  exact (h.changed.next odd).carry tag.flip.step

theorem reset (t : Nat) (ht : t%12=0) (d : Nat) : back t d=back 0 d := by
  suffices eq : ∀ u : Nat,back (t+u) d=back u d by simpa using eq 0
  induction d with
  | zero => intro u;rfl
  | succ d ih =>
    intro u
    funext i
    rw [back,back,Nat.add_assoc,ih,phasePair,phasePair,
      Nat.add_mod,ht,Nat.zero_add,Nat.mod_mod]

end Rule30.Counted
