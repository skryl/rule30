import Rule30.TwoSixChainSwitch
import Rule30.TwoDuplexTape

/-!
Close an eight-tick bus launched by one raw NOR with a seven-tick
selector. Two isolated sites encode the two possible halt outcomes.
Together these add exactly one eight-tick stage to the bus.
-/
namespace Rule30.Two.Six.Final
open Ruler Rotor Rotor.Front Rotor.Front.Pair.Compass Chain
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Gapped

def closeWord (p : Chain.Pair) := 7811+256*p.2.toNat+8*p.1.toNat

def End (x : Row) (j : Int) (p : Chain.Pair) :=
  Fits x (j-14) 14 (closeWord p) ∧ x (j+1)=true

private theorem ports (p : Chain.Pair) :
    closeWord p<2^14 ∧ (closeWord p).testBit 8=p.2 ∧ (closeWord p).testBit 3=p.1 := by
  rcases p with ⟨a,b⟩
  decide +revert +kernel

private theorem table (p : Chain.Pair) (b : Bool) :
    let z := (Band.mk 16 (closeWord p ||| ((b.toNat+2) <<< 14))).after 7
    1<z.width ∧ z.word.testBit 0=pick p b ∧ z.word.testBit 1=true := by
  rcases p with ⟨a,c⟩
  decide +revert +kernel

variable {x : Row} {j : Int} {p : Chain.Pair}

theorem End.raw (h : End x j p) : x (j-6)=p.2 ∧ x (j-11)=p.1 := by
  rw [show j-6=j-14+↑(8:Nat) by omega,show j-11=j-14+↑(3:Nat) by omega]
  exact ⟨(h.1 8 (by decide)).trans (ports _).2.1,(h.1 3 (by decide)).trans (ports _).2.2⟩

theorem End.run (h : End x j p) :
    frame x 7 (j-14)=pick p (x j) ∧ frame x 7 (j-14+1)=true := by
  let b := x j
  have head : Fits x (j-14+↑(14:Nat)) 2 (b.toNat+2) := by
    rw [show j-14+↑(14:Nat)=j by omega]
    intro i l
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · rw [Int.natCast_zero,Int.add_zero]
      change b=(b.toNat+2).testBit 0
      cases b <;> decide
    rw [show j+↑(1:Nat)=j+1 by omega,h.2]
    cases b <;> decide
  have z : (Band.mk 16 (closeWord p ||| ((b.toNat+2) <<< 14))).Has x (j-14) :=
    h.1.join head (ports p).1
  obtain ⟨l,a,c⟩ := table p b
  have r := z.run 7
  exact ⟨by simpa using (r 0 (Nat.lt_trans (by decide) l)).trans a,(r 1 l).trans c⟩

def words (v : Bus) (p : Chain.Pair) : Nat → List Nat
  | 0 => [closeWord p <<< 2]
  | n+1 => Chain.word (v 0)::words (tail v) p n

theorem length (v : Bus) (p : Chain.Pair) (n : Nat) : (words v p n).length=n+1 := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [words,List.length_cons,ih]

variable {n k : Nat} {v : Bus}

def Live (x : Row) (j : Int) (v : Bus) (p : Chain.Pair) (n : Nat) :=
  Duplex.Ready x j (words v p n) ∧ x (j+1)=true

theorem Live.step (h : Live x j v p (n+1)) :
    Block x (j-16) (v 0) ∧ Live (frame x 8) (j-16) (tail v) p n := by
  have block : Block x (j-16) (v 0) := ⟨h.1.1,by rw [show j-16+17=j+1 by omega,h.2]⟩
  exact ⟨block,h.1.2,block.run.2.2⟩

theorem Live.bus (h : Live x j v p n) : Chain.Ready x j v n := by
  induction n generalizing x j v with
  | zero => trivial
  | succ n ih => exact ⟨h.step.1,ih h.step.2⟩

theorem Live.suffix (h : Live x j v p n) (l : k≤n) :
    Live (stage x k) (addr j k) (skip v k) p (n-k) := by
  induction k generalizing x j n v with
  | zero =>
    have e : skip v 0=v := by funext i;simp [skip]
    simpa [stage,addr,Ruler.origin,e]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have e : skip v (k+1)=skip (tail v) k := by
        funext i
        rw [skip,skip,tail,show k+1+i=k+i+1 by omega]
      rw [(Chain.move x j k).1,(Chain.move x j k).2,e,Nat.succ_sub_succ_eq_sub]
      exact ih h.step.2 (by omega)

theorem Live.close (h : Live x j v p n) : End (stage x n) (addr j n) p := by
  obtain ⟨m,u⟩ := h.suffix (Nat.le_refl n)
  rw [Nat.sub_self,words,Duplex.Ready] at m
  refine ⟨?_,u⟩
  intro i hi
  rw [show addr j n-14+↑i=addr j n-16+↑(i+2:Nat) by omega,m.1 _ (by omega),
      Nat.testBit_shiftLeft]
  simp

theorem Live.finish (h : Live x j v p n) :
    let z := frame x (8*n+7)
    z (addr j n-14)=pick p (x j) ∧ z (addr j n-14+1)=true := by
  have e := h.bus.choice (Nat.le_refl n)
  unfold command at e
  have a := h.close.run
  rw [e] at a
  dsimp only
  rw [add]
  exact a

theorem Live.redirect (h : Live x j v p n) (b : Bool) : Live (replace x j b) j v p n :=
  ⟨h.1.agree _ (fun _ l => if_neg (by omega)),by rw [replace,if_neg (by omega),h.2]⟩

end Rule30.Two.Six.Final
