import Rule30.CompassSieveArithmetic

/-!
This fixed cyclic tag system tests equal exponents of two and three
in a unary amount. It enters a doubling loop on a mismatch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Sieve

open Abacus (Segment walk walkAdd here terminal quiet)

def source : Abacus.Program := [.dec false 2 1, .dec true 3 0, .dec true 4 3, .inc false 3]
def table := Abacus.compile source
def node (i z : Nat) := here source (Abacus.phase source i 0) (Abacus.tape source z)
def cost (i z : Nat) := (Abacus.tape source z).length + (Abacus.middle source i z).length

theorem live (i z : Nat) (h : Abacus.fetch source i≠.stop) :
    Segment (node i z)
      (node ((Abacus.fetch source i).branch (z%6)) ((Abacus.fetch source i).out z))
      (cost i z) :=
  (Abacus.firstPass source i z).all.join (Abacus.secondPass source i z h).all

theorem double (z : Nat) : Segment (node 3 z) (node 3 (z*2)) (cost 3 z) := by
  have g := live 3 z (by decide)
  rw [show Abacus.fetch source 3=.inc false 3 by rfl] at g
  simpa only [Abacus.Op.branch,Abacus.Op.out,Abacus.Op.payload,Abacus.Op.factor,
    Abacus.Op.residual,Nat.mul_one,Nat.add_zero] using g

theorem halve (z : Nat) : Segment (node 0 (2*z)) (node 1 z) (cost 0 (2*z)) := by
  have g := live 0 (2*z) (by decide)
  rw [show Abacus.fetch source 0=.dec false 2 1 by rfl] at g
  simpa only [Abacus.Op.branch,Abacus.Op.out,Abacus.Op.payload,Abacus.Op.factor,
    Abacus.Op.residual,show 2*z%6%2=0 by omega,if_true,Nat.mul_one,Nat.add_zero,
    show 2*z/2=z by omega] using g

theorem third (z : Nat) : Segment (node 1 (3*z)) (node 0 z) (cost 1 (3*z)) := by
  have g := live 1 (3*z) (by decide)
  rw [show Abacus.fetch source 1=.dec true 3 0 by rfl] at g
  simpa only [Abacus.Op.branch,Abacus.Op.out,Abacus.Op.payload,Abacus.Op.factor,
    Abacus.Op.residual,show 3*z%6%3=0 by omega,if_true,Nat.mul_one,Nat.add_zero,
    show 3*z/3=z by omega] using g

theorem high (z : Nat) : Segment (node 2 (3*z)) (node 3 z) (cost 2 (3*z)) := by
  have g := live 2 (3*z) (by decide)
  rw [show Abacus.fetch source 2=.dec true 4 3 by rfl] at g
  simpa only [Abacus.Op.branch,Abacus.Op.out,Abacus.Op.payload,Abacus.Op.factor,
    Abacus.Op.residual,show 3*z%6%3=0 by omega,if_true,Nat.mul_one,Nat.add_zero,
    show 3*z/3=z by omega] using g

theorem odd (z : Nat) (a : z%2=1) : Segment (node 0 z) (node 2 z) (cost 0 z) := by
  have g := live 0 z (by decide)
  rw [show Abacus.fetch source 0=.dec false 2 1 by rfl] at g
  simpa only [Abacus.Op.branch,Abacus.Op.out,Abacus.Op.payload,Abacus.Op.factor,
    Abacus.Op.residual,if_neg (by omega : ¬z%6%2=0),show z/2*2+z%6%2=z by omega] using g

theorem low (z : Nat) (a : z%3≠0) : Segment (node 1 z) (node 3 z) (cost 1 z) := by
  have g := live 1 z (by decide)
  rw [show Abacus.fetch source 1=.dec true 3 0 by rfl] at g
  simpa only [Abacus.Op.branch,Abacus.Op.out,Abacus.Op.payload,Abacus.Op.factor,
    Abacus.Op.residual,if_neg (by omega : ¬z%6%3=0),show z/3*3+z%6%3=z by omega] using g

def laps : Nat → Nat → Nat
  | 0,_ => 0
  | l+1,z => cost 0 (6*(6^l*z))+cost 1 (3*(6^l*z))+laps l z

theorem divide (l z : Nat) :
    Segment (node 0 (6^l*z)) (node 0 z) (laps l z) := by
  induction l with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    exact ⟨rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ l ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,laps,show 6*(6^l*z)=2*(3*(6^l*z)) by omega]
    exact ((halve _).join (third _)).join ih

theorem runs (z t : Nat) : quiet (walk (node 3 z) t) := by
  induction t using Nat.strongRecOn generalizing z with
  | ind t ih =>
    have h := double z
    by_cases a : t<cost 3 z
    · exact h.safe _ a
    rw [show t=cost 3 z+(t-cost 3 z) by omega,walkAdd,h.reach]
    have m : 0<cost 3 z := by rw [cost,Abacus.size];omega
    exact ih _ (by omega) _

theorem rejects {c d : Abacus.Config source} {k : Nat}
    (g : Segment c d k) (h : ∀ t, quiet (walk d t)) (t : Nat) :
    quiet (walk c t) := by
  by_cases e : t<k
  · exact g.safe _ e
  rw [show t=k+(t-k) by omega,walkAdd,g.reach]
  exact h _

theorem mismatch (l z : Nat) (a : skew z) :
    ∀ t, quiet (walk (node 0 (6^l*z)) t) := by
  apply rejects (divide l z)
  rcases a with ⟨x,y⟩|⟨x,y⟩
  · apply rejects (odd z x)
    rw [show z=3*(z/3) by omega]
    exact rejects (high _) (runs _)
  rw [show z=2*(z/2) by omega]
  exact rejects ((halve _).join (low _ (by omega))) (runs _)


set_option maxRecDepth 4096 in
theorem done : Segment (node 0 1) (terminal source) 431 := by
  have a : Segment (node 0 1) (node 2 1) 152 := odd 1 rfl
  have b : Segment (node 2 1) (node 4 1) 152 := live 2 1 (by decide)
  have c := (Abacus.firstPass source 4 1).all
  have d := Abacus.skip source 42 101 [true]
  rw [List.append_nil] at d
  exact ((a.join b).join c).join d

theorem accepts (l : Nat) :
    Segment (node 0 (6^l)) (terminal source) (laps l 1+431) := by
  have a := divide l 1
  rw [Nat.mul_one] at a
  exact a.join done

end Rule30.Rotor.Front.Pair.Compass.Sieve
