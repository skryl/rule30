import Rule30.DoubleRelayBypassCode

/-!
The first interior wire in each three-round block tests whether
the stored bit equals the single input cell. A match removes one
of the two interior visits to the shared instruction. Both paths
carry the original side forward to the next block.
-/
namespace Rule30.Two.RelayBypass.Code
open RelayBits (Prefix parity slots)
open RelayRuler (extent padding)
open Choice.Index (tag)
open Seed (input encoding)

def Fits (d m : Nat) := tag (extent 0 d)+↑(1040*slots 0 d+8:Nat)≤m

def board (d : Nat) (e : Bool) := encoding.row (input d e)

def test (d : Nat) (e : Bool) (m w : Nat) :=
  Seed.current (run (board d e) (delay d w)) m

structure Round (d : Nat) (e : Bool) (m w : Nat) (g skip : Bool) : Prop where
  launch : let z := run (board d e) (delay d w-4)
           let s := start w skip g
           Seed.current z m=some s ∧ View s z
  instruction : test d e m w=(if skip then none else some (branch w g))
  wires : let z := run (board d e) (delay d w)
          let c := Choice.center (2*w) (padding 0 d)
          z (c+72)=g ∧ z (c+74)=g

variable {k d w m : Nat} {e b : Bool}

theorem round (p : Prefix d w) (lt : w<d) (e : Bool) (h : Fits d m) :
    let g := parity d ^^ e ^^ parity w
    Round d e m w g (mode d w && g) := by
  have pos : 0<d := by omega
  have a := visit 0 d w false e (by rw [(Seed.indexed _).1];exact p)
    (by rw [(Seed.indexed _).1];exact lt) h
  dsimp only at a ⊢
  rw [(Seed.indexed _).1,Seed.sign,← run_add,show wait d (2*w)+4=delay d w by unfold wait delay;omega] at a
  constructor
  · dsimp only
    rw [board,Seed.launch _ _ pos,Seed.sampled _ pos _ (by unfold delay;omega) h,
      if_neg (by unfold delay;omega),Seed.row]
    have s (f g : Bool) : start w (f && g) g=start w f g := by cases f <;> cases g <;> rfl
    rw [s]
    exact ⟨a.1,a.2.1⟩
  · rw [test,board,Seed.launch _ _ pos,Seed.sampled _ pos _ (by unfold delay;omega) h,
      if_neg (by unfold delay;omega),Seed.row]
    exact a.2.2.1
  dsimp only
  rw [board,Seed.launch _ _ pos,Seed.row]
  exact a.2.2.2

theorem common (r : Entry d w) (e : Bool) (h : Fits d m) :
    test d e m w=some (branch w e) := by
  obtain ⟨p,l⟩ := r.pre.bounds
  rcases (show w=d ∨ w<d by omega) with q|q
  · subst w
    rw [test,delay,Nat.sub_self,Nat.mul_zero,run]
    exact Seed.first d p e h
  have a := (round r.pre q e h).instruction
  rw [r.flag,r.same,Bool.false_and,RelayRuler.switch _ e,Bool.xor_self,Bool.false_xor] at a
  exact a

theorem execute (p : 0<k) (r : Entry d (block b k)) (e : Bool) (h : Fits d m) :
    test d e m (block b k)=some (branch (block b k) e) ∧
    Round d e m (front b k) (e == b) (e && b) ∧
    Round d e m (middle k) (!e) (!e && !b) ∧
    Round d e m k e false := by
  obtain ⟨u,v,w⟩ := order k b
  have l := r.pre.bounds
  obtain ⟨i,j,q,s,t⟩ := path p r
  have a := round i (by omega) e h
  have c := round q (by omega) e h
  have f := round t.pre (by omega) e h
  dsimp only at a c f
  rw [j,t.same,(signs p b).2.1] at a
  rw [s,t.same,(signs p b).2.2] at c
  rw [t.flag,t.same,Bool.false_and,RelayRuler.switch _ e,Bool.xor_self,Bool.false_xor] at f
  refine ⟨common r e h,?_,?_,f⟩
  · cases e <;> cases b <;> cases z : parity k <;> rw [z] at a <;> exact a
  cases e <;> cases b <;> cases z : parity k <;> rw [z] at c <;> exact c

theorem letter (p : 0<k) (xs ys : List Bool) (b e : Bool)
    (h : Fits (encode k (xs++b::ys)) m) :
    let d := encode k (xs++b::ys)
    let u := encode k ys
    test d e m (block b u)=some (branch (block b u) e) ∧
    Round d e m (front b u) (e == b) (e && b) ∧
    Round d e m (middle u) (!e) (!e && !b) ∧
    Round d e m u e false :=
  execute (positive p ys) (enters p xs (b::ys)) e h

theorem output (p : 0<k) (xs : List Bool) (e : Bool) (t : Nat) :
    let d := encode k xs
    Feedback.Wall.detector.fires (run (board d e) t) ↔
      4+t=Choice.time (2*d) (padding 0 d) ∧ e=parity k := by
  dsimp only [board]
  rw [Seed.pulse _ (positive p xs),sign p]

end Rule30.Two.RelayBypass.Code
