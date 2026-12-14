import Rule30.Quad.Decoder

/-!
The two incoming data streams occupy disjoint strips. After thirteen
beats the four choices of receiver differ in precisely two adjacent
sites inside the 142-cell decoder window, for every arrival event.
The same continuation is preserved under all sixteen combinations.
-/
namespace Rule30.Quad
open Packet Plan.Packed Channel
open Preload (Bits Before rewind)
open Weighted (chunk chunk_sound)

def delta : Q → Nat
  | 0 => 0
  | 1 => 0xac8ebee5a28766cdaddb5197eb971
  | 2 => 0x1ce37818137873e9b898b709819aee
  | 3 => 0x1710e9aa699c58eb312d4bd85206d4

def receiver (w : Q) : Nat :=
  0x2f6507abb329df1c407101c40710fc7101c40710fc710fc710fc710fc710fc7101c40710fc710fc710 ^^^
    delta w

theorem same (w : Q) : (receiver w >>> 117) = (receiver 0 >>> 117) :=
  by decide +revert +kernel

def rewindStrip (w : Q) : Nat → Bits → Bits
  | 0,v => v
  | k+1,v => rewindStrip w k (rewind (evolve (receiver w) (12*k)) 12 v)

def emit (w : Q) (v : Bits) (i : Nat) : Bool :=
  if i < 326 then (receiver w).testBit (325-i) else rewindStrip w 13 (undo 6 v) (i-326)

variable {x : Row} {j : Int} {m : Nat} {v : Bits} {w : Q} {c : Option Q}

theorem rewind_ok (h : Has x j 326 (receiver w)) (k : Nat) (le : k ≤ 13)
    (p : Before x j m (rewindStrip w k v)) :
    Before (run x (12*k)) (j+↑(12*k)) m v := by
  induction k generalizing v with
  | zero => simpa [rewindStrip,run] using p
  | succ k ih =>
    rw [rewindStrip] at p
    have u := ih (by omega) p
    rw [Nat.mul_succ,run_add,Int.natCast_add,←Int.add_assoc]
    exact u.beat (h.after _ (by omega)) (by decide)

private def contactRow (w : Q) (c : Option Q) :=
  chunk (326+(packet c).1) (join 1 326 (receiver w) (packet c).2) 52

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem contact_ok (w : Q) (c : Option Q) :
    142 ≤ (contactRow w c).1 ∧
    agree 142 (contactRow w c).2 (mixed w (dest c)) = true := by
  cases c with
  | none => decide +revert +kernel
  | some s => decide +revert +kernel

theorem receive (h : Has x j (packet c).1 (packet c).2)
    (p : Before x j (326+m) (emit w v)) :
    Before (run x 156) (j-326+156) m (undo 6 v) ∧
    Has (run x 156) (j-326+156) 142 (mixed w (dest c)) := by
  have r : Has x (j-326) 326 (receiver w) := by
    intro i hi
    have b := p (325-i) (by omega)
    symm
    rwa [emit,if_pos (by omega),show 325-(325-i)=i by omega,
      show j-1-↑(325-i)=j-326+↑i by omega] at b
  have u : Before x (j-326) m (rewindStrip w 13 (undo 6 v)) := by
    intro i hi
    have b := p (326+i) (by omega)
    rwa [emit,if_neg (by omega),show 326+i-326=i by omega,
      show j-1-↑(326+i)=j-326-1-↑i by omega] at b
  have whole := r.append (m:=(packet c).1) (b:=(packet c).2)
    (by rwa [show j-326+↑(326:Nat)=j by omega])
  have ok := contact_ok w c
  exact ⟨rewind_ok r 13 (by decide) u,
    (chunk_sound whole 52 (by have := ok.1;unfold contactRow at this;omega)).replace ok.1 ok.2⟩

end Rule30.Quad
