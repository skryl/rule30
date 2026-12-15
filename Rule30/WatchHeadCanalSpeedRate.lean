import Rule30.WatchHeadCanalSpeed

/-! No tape or clock is needed to compute the stopping index.
Only the chosen rate, the input and initial placement appear. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East.Speed
open Fast (Clock)
open Compass.Pulse (Word)
variable {e : Encoding} {c : Clock} {w v : Word} {p : Plan.Target}
  {a b d k u : Nat} {r : Int}

def Fits (a b : Nat) (v : Word) := 4*b<(b-a)*(body v+1)

def Catches (e : Encoding) (w : Word) (r : Int) (d a b : Nat) (p : Plan.Target) :=
  ∃ (c : Clock) (k u : Nat), c.x=e.row w ∧ c.E=launch 0 w ∧ Age.Run p.prog c 0 k u ∧
    c.Mark p.prog.size p.mark.val (c.row u) ∧ Fits a b (Age.current p.prog w k) ∧
    position c (3*k) u≤r+↑d+↑(a*(c.P*u)/b:Nat)

def size (e : Encoding) (w : Word) (r : Int) (d a b : Nat) :=
  b*radius e w r d+(b-a)*launch 0 w
def stop (e : Encoding) (w : Word) (r : Int) (d a b : Nat) :=
  (size e w r d a b).log2/3
def decideBy (e : Encoding) (w : Word) (r : Int) (d a b : Nat) (p : Plan.Target) :=
  (List.range (stop e w r d a b+1)).any (test p w)

theorem limit (q : c.x=e.row w) (f : c.E=launch 0 w)
    (g : Age.Run p.prog c 0 k u) (h : Fits a b (Age.current p.prog w k))
    (l : position c (3*k) u≤r+↑d+↑(a*(c.P*u)/b:Nat)) :
    2^(3*k)≤size e w r d a b := by

  have u1 := (clock e q).bound (3*k) u
  have h1 : c.P*u+c.P*c.E=c.P*2^(3*k)*(body (Age.current p.prog w k)+1) := by
    rw [Nat.add_comm,←Nat.mul_add,launchAt g f,formula,Nat.mul_assoc]
  rw [size,←f]
  apply estimate c.positive h1 h
  unfold radius
  omega

theorem bound (q : c.x=e.row w) (f : c.E=launch 0 w)
    (g : Age.Run p.prog c 0 k u) (h : Fits a b (Age.current p.prog w k))
    (l : position c (3*k) u≤r+↑d+↑(a*(c.P*u)/b:Nat)) :
    k≤stop e w r d a b := by
  have m := limit (p:=p) q f g h l
  have z := Nat.two_pow_pos (3*k)
  have := (Nat.le_log2 (by omega : size e w r d a b≠0)).mpr m
  unfold stop;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East.Speed
