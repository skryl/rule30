import Rule30.CopperGuardTwoMask
import Rule30.CopperDeep
import Rule30.CopperFixed

/-!
One actual execution. First the generated command is reached at
its own variable time. A fixed lower bound allows a later, common
date, independent of the input, for the same physical ray.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
open Pulse (Word)
open Queue.Mask (tape)
open CTS (initial)

def deadline (n : Nat) := 2^(head n+3*count n)+2^head n
def vote (w : Word) := decide (true∈w)

theorem twiceSize (w : Word) : (twice w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [twice,List.length_cons,List.length_cons,ih,List.length_cons];omega

theorem ready (w : Word) : Queue.launch (head w.length) (output w)+2^head w.length≤deadline w.length := by
  have h := List.count_le_length (a:=true) (l:=w)
  unfold deadline
  apply Nat.add_le_add_right
  apply Nat.le_trans (Queue.range _ _).2
  apply Nat.pow_le_pow_right (by decide)
  rw [Queue.limit,output,twiceSize,List.length_append,List.length_replicate,count]
  simp
  omega

def Reached (s : Queue.Splice) (w : Word) (a : Nat) :=
  let n := w.length
  let j := head n
  let x := s.deck 0 (data w)
  let y := s.deck j (output w)
  Copper.Steps s prog (count n) a x y ∧
  s.q.after x a=y ∧ s.Pop y j (some (vote w)) (Queue.skip j (vote w)) ∧
  a+2^j≤deadline n

theorem reach (s : Queue.Splice) (w : Word) (g : s.Enabled prog) :
    ∃ a, Reached s w a := by
  have e : (CTS.initial prog (data w)).phase=Queue.phase prog 0 := by
    apply Fin.ext; simp [CTS.initial,Queue.phase]
  obtain ⟨u,l⟩ := leading w
  have ne : (Siren.after (CTS.initial prog (data w)) (count w.length)).tape≠[] := by
    rw [generated];change output w≠[]
    rw [l];simp
  obtain ⟨a,z,f⟩ := Copper.route e ne
  rw [generated,Nat.zero_add] at z f
  change Queue.launch 0 (data w)+a=Queue.launch (head w.length) (output w) at z
  refine ⟨a,f s g,?_,?_,?_⟩
  · change s.q.after (s.row (Queue.launch 0 (data w))) a=s.row (Queue.launch (head w.length) (output w))
    rw [←s.add,z]
  · rw [l]
    exact s.symbol g.1 _ _ _
  have v := ready w
  rw [←z] at v
  omega

theorem opposite (v : Word) (t k : Nat) :
    q.after (q.deck 0 v) (t+2^k) (q.tap k)=(!q.after (q.deck 0 v) t (q.tap k)) := by
  rw [Queue.Panel.deck,q.clock,q.clock,←Nat.add_assoc,Copper.anti]

theorem chooseOn (m : Nat) (e : 0<m) :
    ∃ (u : Word) (D : Nat), true∈u ∧
      deadline (m*u.length)+2^rank (m*u.length)≤D ∧
      ∀ w : Word, w.length=m →
        q.after (q.deck 0 (data (tape w u))) D (q.tap (rank (m*u.length)))=vote w := by
  obtain ⟨u,D,l,h,g⟩ := choose m e deadline
  refine ⟨u,D+2^rank (m*u.length),h,Nat.add_le_add_right l _,fun w z => ?_⟩
  rw [opposite,g w z,answer,vote]
  simp

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
