import Rule30.WatchHeadCanalFrontierRate

/-! Convert any claimed fast causal return on positive inputs into
a finite decision procedure on the original marked source. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
open East
open Fast (Clock)
open Compass.Pulse (Word)

variable {e : Encoding} {c : Clock} {w v : Word} {k u m d a b : Nat} {r : Int}
  {p : Plan.Target}

def stop (e : Encoding) (w : Word) (r : Int) (d a b : Nat) :=
  (size e w r d a b).log2 / 3

def decideBy (e : Encoding) (w : Word) (r : Int) (d a b : Nat) (p : Plan.Target) :=
  (List.range (stop e w r d a b+1)).any (test p w)

theorem limit (h : e.left=wall) (q : c.x=e.row w) (f : c.E=launch 0 w)
    (g : Age.Run p.prog c 0 k u) (s : c.Mark p.prog.size p.mark.val (c.row u))
    (l : m<(Age.current p.prog w k).length) (a1 : Allowed a b m)
    (v : position c (3*k) u≤r+↑d+↑(a*(c.P*u)/b:Nat)) :
    2^(3*k)≤size e w r d a b := by
  have h1 : c.P*u+c.P*c.E=c.P*2^(3*k)*(body (Age.current p.prog w k)+1) := by
    rw [Nat.add_comm,←Nat.mul_add,launchAt g f,formula,Nat.mul_assoc]
  have z := ((c.mark (p:=p) (g.endState (c.start f))).mpr s).2
  rw [size,←f]
  apply estimate c.positive h1 (top z l a1)
  have := bound h q (3*k) u
  omega

theorem feasible (h : e.left=wall) (g : Allowed a b m)
    (s : Speed.Reaches e w r d a b m p) :
    ∃ k≤stop e w r d a b, p.marked (iterateSource CTS.next (CTS.initial p.prog w) k) := by
  obtain ⟨x,i,t,v,j,f,z,u,m1,q,l⟩ := s
  have lim := limit (p:=p) h j f z u m1 g (r:=r) (d:=d) (by have := l.reach;omega)
  refine ⟨i,?_,(x.mark (p:=p) (z.endState (x.start f))).mpr u⟩
  have p1 := Nat.two_pow_pos (3*i)
  have := (Nat.le_log2 (by omega : size e w r d a b≠0)).mpr lim
  unfold stop;omega

theorem reduction (h : e.left=wall) (g : Allowed a b m)
    (s : Halts CTS.next p.marked (CTS.initial p.prog w) → Speed.Reaches e w r d a b m p) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔ decideBy e w r d a b p=true := by
  have y : decideBy e w r d a b p=true ↔
      ∃ k≤stop e w r d a b, p.marked (iterateSource CTS.next (CTS.initial p.prog w) k) := by
    simp [decideBy,exactTest,Nat.lt_succ_iff]
  rw [y]
  exact ⟨fun l => feasible h g (s l),fun ⟨i,_,v⟩ => ⟨i,v⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
