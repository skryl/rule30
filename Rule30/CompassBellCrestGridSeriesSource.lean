import Rule30.CompassBellCrestGridSeriesList

/-!
The marked command in this single cyclic tag queue comes from
the first active index below the bound. Every candidate has a
different fixed physical time, independent of the mask and bound.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series
open Pulse (Word)

def begin (h : Nat) := 2^h*43*(epoch h-15)
def command (h i : Nat) := begin h+(stride h*i+15)
def port (h i : Nat) := 12*(2^h*(epoch h/36)+(1+3*2^h)*i)

theorem synchronized (h i : Nat) : command h i=15+129*port h i := by
  have z : epoch h%36=15 := (capBound _ _ _).2
  have u : 2^h*43*(epoch h-15)=1548*(2^h*(epoch h/36)) := by
    rw [show epoch h-15=36*(epoch h/36) by omega,Nat.mul_assoc,
      ←Nat.mul_assoc 43 36,show 43*36=1548 by decide,Nat.mul_left_comm]
  have y : stride h=1548*(1+3*2^h) := by unfold stride unit;rw [Nat.pow_zero];omega
  rw [command,begin,u,y,Nat.mul_assoc,port];omega

theorem later {i j : Nat} (h : Nat) (g : i<j) : port h i<port h j := by
  have q := Nat.mul_lt_mul_of_pos_left g (show 0<1+3*2^h by omega)
  unfold port;omega

theorem increasing {i j : Nat} (h : Nat) (g : i≤j) : port h i≤port h j :=
  (Nat.lt_or_eq_of_le g).elim (fun x => Nat.le_of_lt (later h x)) (fun x => by rw [x];omega)

structure Bank where
  h : Nat
  n : Nat
  mask : Word
  bound : n≤top h
  shape : mask.length=top h

namespace Bank
variable (a : Bank)
def stages := series a.h a.n 0 a.mask
def seed := line a.stages a.h 0
def atStep := state a.seed
def index := lead a.mask
def testAt := command a.h a.index
abbrev hit := a.index<a.n

theorem uniformStages : Uniform a.stages a.h := uniform _ _ _ _

theorem stageCount : a.stages.length=2^a.h := by
  rw [stages,count,a.shape,top,Nat.sub_add_cancel (Nat.two_pow_pos _)]

theorem arrived : Trip a.seed (begin a.h) (line a.stages 0 a.h) := by
  have z := reduce a.uniformStages a.h 0
  rw [a.stageCount,Nat.add_zero,Nat.pow_zero] at z
  exact z

theorem first (p : a.hit) : First a.seed a.testAt := by
  have e : Earliest a.stages a.index :=
    triggered (by rw [Nat.zero_add,a.shape]) a.bound (by rw [Nat.zero_add];exact p)
  exact a.arrived.arrive (selected e a.uniformStages).first

theorem grows (p : ¬a.hit) (k : Nat) :
    ∃ t≥k,∃ v,Trip a.seed t (body v) ∧ k<v.length := by
  induction k with
  | zero =>
    have d : Dark a.stages :=
      dormant (by rw [Nat.zero_add,a.shape]) a.bound (by rw [Nat.zero_add];exact Nat.le_of_not_gt p)
    obtain ⟨v,e,b⟩ := settled d a.uniformStages (by rw [a.stageCount];exact Nat.two_pow_pos _)
    exact ⟨_,Nat.zero_le _,_,a.arrived.join e,b⟩
  | succ k ih =>
    obtain ⟨t,l,v,e,b⟩ := ih
    exact ⟨_,by rw [bodySize];omega,_,e.join (trip (growing v)),by rw [growth];omega⟩

theorem quiet (p : ¬a.hit) : Silent a.seed := by
  obtain ⟨_,_,_,e,b⟩ := a.grows p 0
  exact e.silent (endless _ b)

theorem verdict : accepts a.seed ↔ a.hit := by
  constructor
  · rintro ⟨i,m⟩;exact Classical.byContradiction (fun b => a.quiet b i m)
  intro p;exact ⟨_,(a.first p).2⟩

theorem live (j : Nat) (l : j<a.testAt) : ¬target.marked (a.atStep j) := by
  by_cases p : a.hit
  · exact (a.first p).1 j l
  exact a.quiet p j

end Bank
end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series
