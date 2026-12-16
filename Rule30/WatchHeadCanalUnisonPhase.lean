import Rule30.WatchHeadCanalUnisonAlias

import Rule30.ForwardLoomBobbinNonregular

/-! The launch-age residue for a concatenation is determined by
two finite prefix residues and the suffix. The moving view of
a translated starting row depends only on its total elapsed time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
open Compass.Pulse (Word)
open Fast (Clock)
open Ruler (frame)

namespace Phase

def join {n m : Nat} (a : Fin n) (b : Fin m) : Fin (n*m) :=
  ⟨a.val+n*b.val,by
    have l := Nat.mul_le_mul_left n (show b.val+1≤m from b.isLt)
    rw [Nat.mul_succ] at l
    omega⟩

theorem separate {n m : Nat} {a c : Fin n} {b d : Fin m} (h : join a b=join c d) :
    a=c ∧ b=d := by
  have g : a.val+n*b.val=c.val+n*d.val := congrArg Fin.val h
  have p : 0<n := by omega
  have x := congrArg (fun z => z%n) g
  have y := congrArg (fun z => z/n) g
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt c.isLt] at x
  simp only [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt a.isLt,Nat.div_eq_of_lt c.isLt] at y
  exact ⟨Fin.ext x,Fin.ext (by omega)⟩

def front (u : Word) := u.flatMap ForwardLoom.Bobbin.Logic.bit

def summary (m : Nat) (h : 0<m) (u : Word) :=
  join (⟨Queue.body (front u)%m,Nat.mod_lt _ h⟩ : Fin m)
    (⟨2^(3*(front u).length)%m,Nat.mod_lt _ h⟩ : Fin m)

def startAge (u : Word) := Queue.launch 0 (input u)

theorem append {u v : Word} {m : Nat} {g : 0<m} (h : summary m g u=summary m g v)
    (w : Word) : startAge (u++w)%m=startAge (v++w)%m := by
  obtain ⟨e,f⟩ := separate h
  have a : Queue.body (front u)%m=Queue.body (front v)%m := congrArg Fin.val e
  have b : 2^(3*(front u).length)%m=2^(3*(front v).length)%m := congrArg Fin.val f
  have split (z : Word) : input (z++w)=front z++input w := by
    simp [input,ForwardLoom.Bobbin.Fifo.load,front,List.flatMap_append]
  have d : Queue.body (input (u++w))%m=Queue.body (input (v++w))%m := by
    rw [split,split,Queue.append,Queue.append,Nat.add_mod,Nat.add_mod (Queue.body (front v)),
      Nat.mul_mod,Nat.mul_mod (2^(3*(front v).length)),a,b]
  rw [startAge,startAge,Queue.formula,Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,
    Nat.add_mod,Nat.add_mod (Queue.body (input (v++w))),d]

def stops (u : Word) := ∃k,tape u k=[]

abbrev Movie := Nat → Int → Bool

def movie (x : Row) (t : Nat) : Movie :=
  fun h j => run x (t+h) (j+↑t)

def lag (q : Clock) (u : Word) := q.P*startAge u

theorem installed (q : Clock) (u : Word) :
    (start (input u) q).x=frame q.x (lag q u) := rfl

theorem viewed (q : Clock) (u : Word) (t h : Nat) (j : Int) :
    movie (start (input u) q).x t h j=frame q.x (lag q u+t+h) (j-↑h) := by
  rw [movie,installed, Nat.add_assoc,Ruler.add,Ruler.frame,
    show j-↑h+↑(t+h:Nat)=j+↑t by omega]

end Phase
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
