import Rule30.CompassSieveWords

/-!
The input is interpreted by this one table. Equality takes a fixed
positive number of pops for the chosen width. A strict inequality
goes to an infinite loop after the failing division.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Sieve

open Abacus (Word Segment walk terminal quiet here)

def middle (v : Nat) := Abacus.middle source 0 (6*v)
def stage (v : Nat) := here source 2 (middle v)
def installed (n : Nat) (u : Word) (a b : Nat) :=
  CTS.initial table (input n u a b)
def prep (n h v : Nat) := bits n h+(middle v).length+cost 1 (3*v)
def last (n h : Nat) := prep n h (target n h)+(laps (height n h) 1+431)
def pops (n h : Nat) := last n h+1
def depth (n h : Nat) := 3*pops n h+2

theorem first (n a b : Nat) (u : Word) (e : b≤a) (l : a≤n) :
    Segment (installed n u a b) (stage (work n u a b)) (bits n u.length) := by
  have f : Abacus.Acts source 0 Abacus.ender 2 (Abacus.trailer source 0 0) :=
    Abacus.fire source 0 (by decide)
  have g := ((accumulate n a b u e l).join f).all
  rw [List.append_assoc] at g
  have d (v : Nat) : middle v=bank v++Abacus.trailer source 0 0 := by
    rw [middle,Abacus.middle,Nat.mul_mod_right,
      show Abacus.fetch source 0=.dec false 2 1 by rfl,Abacus.Op.payload,
      show 6*v/2=3*v by omega]
    rfl
  rw [stage,d,←length n a b u l]
  exact g

theorem lower (v : Nat) :
    Segment (stage v) (node 1 (3*v)) (middle v).length := by
  have g := (Abacus.secondPass source 0 (6*v) (by decide)).all
  rw [Abacus.dest,Abacus.Op.out,Nat.mul_mod_right,
    show Abacus.fetch source 0=.dec false 2 1 by rfl,Abacus.Op.payload,
    show 6*v/2=3*v by omega] at g
  simpa only [Abacus.Op.factor,Abacus.Op.branch,Abacus.Op.residual,if_true,
    Nat.zero_mod,Nat.mul_one,Nat.add_zero] using g

theorem entered (n a b : Nat) (u : Word) (e : b≤a) (l : a≤n) :
    let v := work n u a b
    Segment (installed n u a b) (node 0 v) (prep n u.length v) :=
  ((first _ _ _ _ e l).join (lower _)).join (third _)

theorem matched (n a : Nat) (u : Word) (l : a≤n) :
    Segment (installed n u a a) (terminal source) (last n u.length) := by
  have g := entered n a a u (Nat.le_refl _) l
  have e : work n u a a=target n u.length := by simp [work,fill]
  dsimp only at g
  rw [e] at g
  exact g.join (accepts _)

theorem silence (n a b : Nat) (u : Word) (c : 0<weight u) (e : b<a) (l : a≤n) :
    ∀ t, quiet (walk (installed n u a b) t) := by
  have g := entered n a b u (Nat.le_of_lt e) l
  dsimp only at g
  apply rejects g
  obtain ⟨m,z,f,h⟩ := splitExcess n u.length _ (a-b) c List.count_le_length (by omega) (by omega)
  rw [work,f]
  exact mismatch _ _ h

theorem sourceTest (n a b : Nat) (u : Word) (c : 0<weight u) (e : b≤a) (l : a≤n) :
    Halts CTS.next CTS.halted (installed n u a b) ↔ a=b := by
  constructor
  · rintro ⟨t,g⟩
    apply Nat.le_antisymm _ e
    exact Nat.le_of_not_gt fun h => (silence n a b u c h l t).1 g
  rintro rfl
  refine ⟨pops n u.length,?_⟩
  change CTS.halted (walk _ (last n u.length+1))
  rw [Abacus.walkAdd,(matched n a u l).reach,
    show walk (terminal source) 1=Abacus.empty source from Abacus.exhaust source]
  rfl

theorem roomAt (n h : Nat) : bits n h≤pops n h := by
  unfold pops last prep
  omega

end Rule30.Rotor.Front.Pair.Compass.Sieve
