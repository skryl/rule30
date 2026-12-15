import Rule30.CompassBellApertureSevenSoundPortTideReturn
import Rule30.CompassBellApertureSevenSoundPortTidePhase

/-!
A collision that even a perfect phase filter misses. An illegal
51-bit launch gives exactly the same guarded high pulse in the
same phase. The western echo distinguishes them at the same site.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Pulse (Word)
open Ruler (frame)

def cut := crest.take 51
def fake (i : Nat) := Queue.launch (address i) cut

theorem phase (i : Nat) : fake i%13=4 :=
  Source.locked i cut (by decide +kernel)

theorem diff (i : Nat) (v : Word) :
    Queue.launch (address i) (crest++v)=
      fake i+2^(address i+155)*(1+2*Queue.body (List.replicate 7 false++v)) := by
  rw [show crest=cut++List.replicate 8 false from rfl,List.append_assoc,Queue.added,
    List.replicate_succ,List.cons_append,Queue.body,show Queue.limit (address i) cut=
      address i+153 from rfl,Nat.add_comm]
  rw [show address i+155=address i+153+2 from rfl,Nat.pow_add 2 (address i+153) 2,
    Nat.mul_assoc]
  unfold fake
  have a (s : Nat) : 4+2*false.toNat+8*s=2^2*(1+2*s) := by simp [Bool.toNat];omega
  rw [a]

variable {c : Clock} {i m n : Nat} {v : Word}

theorem separate (e : c.E+m=fake i)
    (f : c.E+n=Queue.launch (address i) (crest++v)) :
    m<n ∧ Rightmost (c.row n) (c.row m) (echoTap c i) := by
  let u := Queue.body (List.replicate 7 false++v)
  have g : n=m+2^(address i+155)*(1+2*u) := by
    rw [diff,←e] at f
    unfold u;omega
  have := Nat.mul_pos (Nat.two_pow_pos (address i+155)) (show 0<1+2*u by omega)
  rw [g,echoTap]
  refine ⟨by omega,?_,c.periodic _ _ _⟩
  rw [c.stride,decide_eq_true (by omega),Bool.xor_true]
  simp

private theorem viewed (c : Clock) (i n t : Nat) :
    run (run c.x (c.P*n)) t (spot c i n-69)=
    frame (c.row n) t (pivot c i-69-↑t) := by
  rw [Clock.row,←Ruler.add,frame,←run_add,spot]
  congr 1;omega

theorem matching (d : Rightmost (c.row n) (c.row m) (echoTap c i))
    (h : High (run c.x (c.P*n)) (spot c i n)) :
    High (run c.x (c.P*m)) (spot c i m) := by
  have s := down c i
  refine ⟨?_,?_,?_⟩
  · intro j l
    rw [h.strip j l,spot,spot,
      show pivot c i+↑(c.P*n:Nat)-29+↑j=pivot c i-29+↑j+↑(c.P*n:Nat) by omega,
      show pivot c i+↑(c.P*m:Nat)-29+↑j=pivot c i-29+↑j+↑(c.P*m:Nat) by omega]
    exact d.2 _ (by omega)
  · exact (d.2 (pivot c i) (by omega)).symm.trans h.start
  intro t l
  have a := h.clock t l
  rw [viewed] at a ⊢
  exact ((Ruler.front d t).2 _ (by omega)).symm.trans a

private theorem later (c : Clock) (i n : Nat) :
    run (run c.x (c.P*n)) (lag c i) (spot c i n-13)=
      frame (c.row n) (lag c i) (echoTap c i) := by
  rw [Clock.row,←Ruler.add,frame,←run_add,spot]
  have := (spacing c i).2
  congr 1;omega

theorem rejected (d : Rightmost (c.row n) (c.row m) (echoTap c i))
    (h : Rejoin (run c.x (c.P*n)) (spot c i n) (lag c i)) :
    ¬Rejoin (run c.x (c.P*m)) (spot c i m) (lag c i) := by
  intro g
  have z := (h 0 (by decide)).trans (g 0 (by decide)).symm
  rw [Nat.add_zero,later,later] at z
  exact (Ruler.front d _).1 z

theorem collision (l : Local c i) (r : Returns c i) (e : c.E+m=fake i)
    (f : c.E+n=Queue.launch (address i) (crest++v)) :
    m<n ∧ Pulse (run c.x (c.P*n)) (spot c i n) ∧
      Pulse (run c.x (c.P*m)) (spot c i m) ∧
      Rejoin (run c.x (c.P*n)) (spot c i n) (lag c i) ∧
      ¬Rejoin (run c.x (c.P*m)) (spot c i m) (lag c i) := by
  obtain ⟨u,d⟩ := separate e f
  have h : High (run c.x (c.P*n)) (spot c i n) := l n true v f
  exact ⟨u,h.pulse,(matching d h).pulse,r n v f,rejected d (r n v f)⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide
