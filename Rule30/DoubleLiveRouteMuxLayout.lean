import Rule30.DoubleLiveRouteMuxEncoding
import Rule30.DoubleLiveRouteMuxTape

/-!
A packet now occupies only one 96-tick slot per physical bit,
with one extra tag slot. Prove equality of the expanded logical
signals to the earlier four-lane layout for the entire trace.
-/
namespace Rule30.Two.Grid.Mux
open Ray (Label State)
open Double.Live
open Triple (Program)
open Mirror (pitch place)

variable {m h x y b k j : Nat} {p : Program m} {z : Row}

def count (m h : Nat) := pitch m h*(h+1)

def layout (p : Program m) (h x y b : Nat) : Tape := fun n =>
  let i := b+n/length m
  if i<count m h then unitAt p h x y (i/pitch m h) (i%pitch m h) (n%length m)
  else idle

def board (p : Program m) (h x y : Nat) (q : Label m) : Job where
  tape := layout p h x y (place h 0 h h q)
  bound := length m*count m h
  stop i l := by
    have u : count m h≤i/length m :=
      (Nat.le_div_iff_mul_le (by unfold length;omega)).mpr (by rw [Nat.mul_comm];exact l)
    simp [layout,if_neg (show ¬place h 0 h h q+i/length m<count m h by omega)]

def load (p : Program m) (h : Nat) (q : Label m) (v : List Bool) :=
  board p h (v.count true) (v.count false) q
def encoder (p : Program m) (h : Nat) (q : Label m) := encoding (load p h q)
def installed (p : Program m) (h : Nat) (s : State m) :=
  (encoder p h s.pc).row (input s.x s.y)

theorem prepare (p : Program m) (h : Nat) (s : State m) :
    Fits (installed p h s) (layout p h s.x s.y (place h 0 h h s.pc)) := by
  have g := encoded (load p h s.pc) (input s.x s.y)
  rw [show load p h s.pc (input s.x s.y)=board p h s.x s.y s.pc by
    simp [load,input,List.count_replicate]] at g
  exact g

theorem placed (g : Fits z (layout p h x y b)) (k : Nat) (l : j<length m) :
    block m (column z) k j=if b+k<count m h then
      (unitAt p h x y ((b+k)/pitch m h) ((b+k)%pitch m h) j).out else false := by
  have a : 0<length m := by unfold length;omega
  rw [block,drop,(g.select _).2]
  simp only [layout,Nat.mul_add_div a,Nat.div_eq_of_lt l,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt l]
  split <;> rfl

theorem matches_at (g : Fits z (layout p h x y b)) (k : Nat) (l : j<Triple.length m) :
    Triple.block m (expand m (column z)) k j=
      (Triple.tape p h x y (Triple.length m*(b+k)+j)).out := by
  rw [expanded_at _ _ _ l]
  have f : 0<Triple.length m := by unfold Triple.length;omega
  have e : Triple.length m*(b+k)+j<Triple.extent m h ↔ b+k<count m h := by
    rw [show Triple.extent m h=Triple.length m*count m h by rfl]
    constructor
    · intro u
      by_cases v : b+k<count m h
      · exact v
      have := Nat.mul_le_mul_left (Triple.length m) (Nat.le_of_not_gt v)
      omega
    intro u
    have a := Nat.mul_le_mul_left (Triple.length m) (show b+k+1≤count m h from u)
    rw [Nat.mul_succ] at a
    omega
  simp only [Triple.tape,e,Nat.mul_add_div f,Nat.div_eq_of_lt l,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt l]
  by_cases v : b+k<count m h
  · rw [if_pos v]
    exact scatter_eq _ _ _ _ _ _ (fun r u => (placed g k u).trans (if_pos v)) _ l
  rw [if_neg v]
  have nine : 9<length m := by unfold length span;have := bit_pos m;omega
  have a (r : Nat) (u : r<length m) : block m (column z) k r=false :=
    (placed g k u).trans (if_neg v)
  rw [scatter,a 0 (by omega),if_neg (by decide)]
  split <;> exact a _ (by omega)

theorem agrees (g : Fits z (layout p h x y b)) :
    Triple.aligned p h x y b (expand m (column z)) := by
  intro n
  let k := n/Triple.length m
  have f := matches_at g k (Nat.mod_lt n (show 0<Triple.length m by unfold Triple.length;omega))
  have a : Triple.length m*k+n%Triple.length m=n := Nat.div_add_mod _ _
  rw [Triple.block,drop,a,Nat.mul_add,Nat.add_assoc,a] at f
  exact f

theorem expand_eq (p : Program m) (h : Nat) (s : State m) :
    expand m (column (installed p h s))=Triple.observations p h s := by
  have g := Triple.encoded (Triple.load p h s.pc) (input s.x s.y)
  rw [show Triple.load p h s.pc (input s.x s.y)=Triple.board p h s.pc s.x s.y by
    simp [Triple.load,input,List.count_replicate]] at g
  funext n
  exact (agrees (prepare p h s) n).trans (g.gate n).2.2.2.symm

end Rule30.Two.Grid.Mux
