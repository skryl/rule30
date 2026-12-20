import Rule30.GridRevisitOdometerBoard

/-!
For a sufficiently long delay, every prescribed finite word occurs at
the taps. Two chosen lower digits have a context in which they control
a higher write. The phase witnessing that context is an external
observation. Separately, the arriving pulse switches a gate on its own.
-/
namespace Rule30.Grid.Revisit.Meter
open Ruler (frame)
open Ruler.Tapped.Flow (Digital)
open HiddenTile
open Transit.Lag (Assignment)

theorem bound (i : Nat) : leading (2^i)≤tap i := by
  apply Int.le_of_not_gt
  intro h
  have p := (front (2^i)).2 (tap i) (by omega)
  apply (digit i).edge.1
  exact p.trans (if_pos (western i) : base (tap i)=false).symm

namespace Board
open Quart (Job State)
open Quart.Finite (legal)

noncomputable def taps (a : Nat) (qs : List Job) (w : Bits) (s : State) (k i : Nat) :=
  frame (reading a qs w s) (17*k) (tap i)

variable {a : Nat} {qs : List Job} {w : Bits} {s : State} {n m : Nat}

theorem read (h : legal s qs) (a : Nat) (p : 2^m≤delay qs w s)
    (b : n≤2^m) {i : Nat} (l : i<m) : taps a qs w s n i=bank (a+n) i := by
  have g : 2^i≤delay qs w s := Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt l)) p
  have e := enough qs w s a (2^i) g
  have v := bound i
  exact allDigits h _ _ (by omega) _ (by unfold leading at e v;omega) (western i)

theorem count (a : Nat) : Digital (fun n i => bank (a+n) i) := by
  intro i n
  dsimp only
  rw [←Nat.add_assoc]
  exact digital _ _

theorem complete (h : legal s qs) (a : Nat) (p : 2^m≤delay qs w s) (v : Nat → Bool) :
    ∃k, k<2^m ∧ ∀i,i<m → taps a qs w s k i=v i := by
  obtain ⟨k,b,z⟩ := Transit.Lag.assign (count a) m v
  refine ⟨k,b,fun i l => ?_⟩
  rw [read h a p (Nat.le_of_lt b) l]
  simpa using z 0 i l

theorem nonlinear (h : legal s qs) (a : Nat) (p : 2^m≤delay qs w s)
    {i j : Nat} (q : i<j) (r : j<n) (u : n<m) :
    ∃ aux l v z, ∀ b c tail, ∃ k, k<2^m ∧
      Assignment (taps a qs w s) i j n aux l v z b c tail m k := by
  obtain ⟨aux,l,v,z,g⟩ := Transit.Lag.operation (count a) q r
  refine ⟨aux,l,v,z,fun b c tail => ?_⟩
  obtain ⟨k,d,f⟩ := g b c tail m u
  have e := f 0
  rw [Nat.mul_zero,Nat.add_zero] at e
  refine ⟨k,d,?_,?_,?_⟩
  · intro o lo
    rw [read h a p (Nat.le_of_lt d) (by omega : o<m)]
    exact e.1 o lo
  · intro o lo hi
    rw [read h a p (Nat.le_of_lt d) hi]
    exact e.2.1 o lo hi
  rw [read h a p (by omega : k+1≤2^m) u]
  exact e.2.2

theorem sensitivity (h : legal s qs) (a : Nat) (w : Bits) :
    let d := delay qs w s
    let v := low (a+d)
    let y := frame (reading a qs w s) (17*d+9)
    y 0=false ∧ (frame (set y) 3 (-5)≠frame y 3 (-5) ↔ middle v≠last v) := by
  dsimp only
  have e : ∀ i : Int, -5≤i →
      frame (reading a qs w s) (17*delay qs w s+9) i=
        frame (meter (ideal a qs w s) qs w) (17*delay qs w s+9) i :=
    fun i hi => reaches _ _ _ _ _ i (by unfold floor;omega)
  have p : ∀i : Int, -5≤i →
      set (frame (reading a qs w s) (17*delay qs w s+9)) i=
      set (frame (meter (ideal a qs w s) qs w) (17*delay qs w s+9)) i := by
    intro i hi
    rw [set,set,e i hi]
  rw [e 0 (by decide),Ruler.same e 3 (-5) (by decide),Ruler.same p 3 (-5) (by decide)]
  exact (ready h a w).sensitive

end Board
end Rule30.Grid.Revisit.Meter
