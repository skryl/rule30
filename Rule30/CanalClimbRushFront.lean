import Rule30.CanalClimbRushLast

namespace Rule30.CanalClimb.Rush
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet CanalClimb.Return QueueVeto.Contact

open Plan.Packed (join)

def point (n s : Nat) := 139*(n:Int)+s

structure Source (x : Row) (n s : Nat) : Prop where
  space : 204≤s
  prefixEq : ∀ i<point n s, x i=stock (n+1) i

variable {x : Row} {n s w t z : Nat}

theorem Source.same (h : Source x n s) (i : Int) (u : i+t<point n s) :
    run x t i=run (stock (n+1)) t i :=
  light_cone fun j _ hj => h.prefixEq j (by omega)

theorem Source.zeros (h : Source x n s) (u : t<16*n) :
    Has (run x t) (point n s-t-2) 2 0 := by
  have l := h.space
  intro i hi
  rw [h.same _ (by omega),clear (by omega) (by unfold point;omega)]
  simp

def advance (z : Nat) : Nat → Nat
  | 0 => z
  | a+1 => evolve (join 1 2 0 (advance z a)) 1

theorem Source.flight (h : Source x n s) (u a : Nat) (l : u+a≤16*n)
    (f : Has (run x u) (point n s-u) w z) :
    Has (run x (u+a)) (point n s-↑(u+a:Nat)) w (advance z a) := by
  induction a with
  | zero => exact f
  | succ a ih =>
    have q := h.zeros (t:=u+a) (by omega)
    have g := q.append (by rw [show point n s-↑(u+a:Nat)-2+↑(2:Nat)=
      point n s-↑(u+a:Nat) by omega];exact ih (by omega) :
        Has (run x (u+a)) (point n s-↑(u+a:Nat)-2+↑(2:Nat)) w (advance z a))
    have v := g.after 1 (m:=w) (by omega)
    rw [←run_add,show point n s-↑(u+a:Nat)-2+↑(1:Nat)=point n s-↑(u+(a+1):Nat)
      by omega] at v
    exact v

theorem Source.front (h : Source x n s) (hn : 0<n) (f : Has x (point n s) w z)
    (v : Nat) (a : agree w (advance z 16) v=true) (b : agree w (advance v 16) v=true) :
    Has (run x (16*n)) (edge n+s) w v := by
  have aux (k : Nat) (l : k+1≤n) :
      Has (run x (16*(k+1))) (point n s-↑(16*(k+1):Nat)) w v := by
    induction k with
    | zero =>
      exact (h.flight 0 16 (by omega) f).replace (by omega) a
    | succ k ih =>
      have g := (h.flight (16*(k+1)) 16 (by omega) (ih (by omega))).replace (by omega) b
      rwa [show 16*(k+1)+16=16*(k+1+1) by omega] at g
  have q := aux (n-1) (by omega)
  rwa [show n-1+1=n by omega,show point n s-↑(16*n:Nat)=edge n+s by unfold point edge;omega] at q

end Rule30.CanalClimb.Rush
