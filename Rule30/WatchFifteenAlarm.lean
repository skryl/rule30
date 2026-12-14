import Rule30.WatchFifteenProgram

/-!
The period-fifteen background needs no release program.
An AND result chooses between two different speeds. The slower
branch performs an unbounded number of the controlled rewrites
as the count in the input increases.
-/
namespace Rule30.Watched.Control.Fifteen

theorem Fast.report {x : Nat} (h : Fast x) (d : Nat) : First (seed d x) (36*d+8) := by
  obtain ⟨a,b,c⟩ := h.drain d 0
  rw [Nat.zero_add] at a b
  have t := follow a
  rw [b,show 9*(4*d)=36*d by omega,pack] at t
  apply t.completes
  apply exit
  rw [fire_match ((Match.same (n:=20) c).restrict (by decide)) (by decide)]
  decide +kernel

namespace Gate

def launchTime (f : Bool) := if f then 144 else 252
def reportTime (k : Nat) (f : Bool) :=
  if f then 36*(k+4)+8 else 252+(elapsed 10 k+offset (index 10 k))

variable {x : Nat} {a b : Bool}

theorem Data.leg (h : Data x a b) (k : Nat) :
    let f := a && b
    Gap (seed (k+4) x) (launchTime f) (seed k (result x false f)) ∧
    Branch false f (result x false f) := by
  obtain ⟨p,_,u,z⟩ := h.run false
  rw [Bool.xor_false] at u z
  obtain ⟨a₁,b₁,_⟩ := h.begin k
  have g := follow a₁
  rw [b₁,combine k 3] at g
  obtain ⟨a₂,b₂⟩ := through u k
  have t := follow a₂
  rw [b₂] at t
  have e (f : Bool) : launchTime f=9*3+9*steps false f := by cases f <;> decide
  dsimp only
  rw [e]
  exact ⟨g.trans t,z⟩

theorem Data.report (h : Data x a b) (k : Nat) :
    First (seed (k+4) x) (reportTime k (a && b)) := by
  obtain ⟨p,q⟩ := h.leg k
  cases e : (a && b) <;> rw [e] at p q
  · exact p.completes (Word.report (i:=10) q k)
  rw [reportTime,if_pos rfl,show 36*(k+4)+8=144+(36*k+8) by omega]
  exact p.completes (Fast.report q k)

theorem Data.returning (h : Data x a b) (e : (a && b)=false) (n k : Nat) :
    ∃ y, Gap (seed (k+12+11*n) x) (738+693*n) (seed k y) ∧ Word 7 y := by
  obtain ⟨p,q⟩ := h.leg (k+11*n+8)
  rw [e] at p q
  change Word 10 _ at q
  have t := q.travel 8 (k+11*n)
  have r : Word 7 (after 10 (result x false false) 8) := (q.drain 8 (k+11*n)).1
  obtain ⟨g,z⟩ := r.recurs n k
  rw [show k+12+11*n=k+11*n+8+4 by omega]
  exact ⟨_,(p.trans t).trans g,z⟩

theorem Data.last (h : Data x a b) (e : (a && b)=false) (n : Nat) :
    let s := seed (13+11*n) x
    First s (819+693*n) ∧
    First (Watched.flip (Rule30.run s (738+693*n)) 29) 70 := by
  obtain ⟨y,p,q⟩ := h.returning e n 1
  obtain ⟨a,b⟩ := q.earlier
  have z := p.completes a
  rw [show 738+693*n+81=819+693*n by omega] at z
  dsimp only
  rw [show 13+11*n=1+12+11*n by omega,p.eq]
  exact ⟨z,b⟩

end Gate
end Rule30.Watched.Control.Fifteen
