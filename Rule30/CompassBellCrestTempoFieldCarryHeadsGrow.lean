import Rule30.CompassBellCrestTempoFieldCarryHeadsThird

/-! False probes renew the trailer and double the H count forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
open Pulse (Word)
open Phase (parity)

def renew (n : Nat) := cfg 8 (S false++hs n)
def cycle (n : Nat) := 32+32*n

theorem copies (n : Nat) (v : Word) :
    Path (cfg 8 (hs n++v)) (32*n) (cfg 8 (v++hs (2*n))) := by
  induction n generalizing v with
  | zero => simp [hs,Path,go,iterateSource]
  | succ n ih =>
    have p : Path (cfg 8 (H++(hs n++v))) 32
        (cfg 8 ((hs n++v)++hs 2)) := pass 8 H _ (by decide)
    have q := ih (v++hs 2)
    rw [←List.append_assoc] at q
    rw [hs,List.append_assoc,show 32*(n+1)=32+32*n by omega,
      show 2*(n+1)=2+2*n by omega,hsAppend,←List.append_assoc v]
    exact p.then q

theorem generation (n : Nat) : Path (renew n) (cycle n) (renew (2*n)) := by
  have p : Path (renew n) 32 (cfg 8 (hs n++S false)) := pass 8 (S false) _ (by decide)
  exact p.then (copies n (S false))

theorem live (n i : Nat) : ¬target.marked (go (renew n) i) := by
  induction i using Nat.strongRecOn generalizing n with
  | ind i ih =>
    by_cases h : i<cycle n
    · exact (generation n).2 i h
    rw [show i=cycle n+(i-cycle n) by omega,plus,(generation n).1]
    exact ih _ (by unfold cycle at *;omega) _

theorem doubles (n k : Nat) : ∃i,go (renew n) i=renew (2^k*n) := by
  induction k with
  | zero => exact ⟨0,by rw [Nat.pow_zero,Nat.one_mul];rfl⟩
  | succ k ih =>
    obtain ⟨i,h⟩ := ih
    refine ⟨i+cycle (2^k*n),?_⟩
    rw [plus,h,(generation _).1,Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc]

theorem growth (w : Word) (h : parity w=false) :
    Path (start w) (command w w) (renew (mass false w+1)) := by
  have p := prefixPath w []
  rw [List.append_nil,entry,List.append_nil,h,blocks,List.nil_append,trailer,List.append_assoc] at p
  exact p

theorem grows (w : Word) (h : parity w=false) (k : Nat) :
    ∃i, (go (start w) i).tape.length=32+32*(2^k*(mass false w+1)) := by
  obtain ⟨i,d⟩ := doubles (mass false w+1) k
  refine ⟨command w w+i,?_⟩
  rw [plus,(growth w h).1,d]
  change (S false++hs _).length=_
  rw [List.length_append,hsLength]
  rfl

theorem quiet (w : Word) (h : parity w=false) (i : Nat) :
    ¬target.marked (go (start w) i) := by
  by_cases q : i<command w w
  · exact (growth w h).2 i q
  rw [show i=command w w+(i-command w w) by omega,plus,(growth w h).1]
  exact live _ _

theorem marked (w : Word) :
    Halts CTS.next target.marked (start w) ↔ parity w=true := by
  constructor
  · rintro ⟨i,h⟩
    cases q : parity w
    · exact False.elim (quiet w q i h)
    rfl
  intro h
  refine ⟨probe w,?_⟩
  change target.marked (go _ _)
  rwa [(checkPath w).1,testTerminal]

theorem firstMark (w : Word) (h : parity w=true) :
    target.marked (go (start w) (probe w)) ∧
      ∀i<probe w, ¬target.marked (go (start w) i) :=
  ⟨by rwa [(checkPath w).1,testTerminal],(checkPath w).2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
