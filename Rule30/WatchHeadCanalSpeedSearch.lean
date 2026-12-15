import Rule30.WatchHeadCanalSpeedTape

/-! A decision bound for any rational return time. The witness
may choose a different Fast clock and a different launch for
every word. It need only exist on positive words. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East.Speed
open Fast (Clock)
open Compass.Pulse (Word)
variable {e : Encoding} {c : Clock} {w v : Word} {p : Plan.Target}
  {a b d k u : Nat} {r : Int}

theorem searchIff : decideBy e w r d a b p=true ↔
    ∃ k≤stop e w r d a b, p.marked (iterateSource CTS.next (CTS.initial p.prog w) k) := by
  simp [decideBy,exactTest,Nat.lt_succ_iff]

theorem reduction
    (h : Halts CTS.next p.marked (CTS.initial p.prog w) → Catches e w r d a b p) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔ decideBy e w r d a b p=true := by
  rw [searchIff]
  constructor
  · intro g
    obtain ⟨x,i,t,s,f,z,m,q,l⟩ := h g
    exact ⟨i,bound (p:=p) s f z q l,(x.mark (p:=p) (z.endState (x.start f))).mpr m⟩
  rintro ⟨i,_,y⟩
  exact ⟨i,y⟩


def Reaches (e : Encoding) (w : Word) (r : Int) (d a b m : Nat) (p : Plan.Target) :=
  ∃ (c : Clock) (k u t : Nat), c.x=e.row w ∧ c.E=launch 0 w ∧
    Age.Run p.prog c 0 k u ∧ c.Mark p.prog.size p.mark.val (c.row u) ∧
    m<(Age.current p.prog w k).length ∧ t≤d+a*(c.P*u)/b ∧
    Responds (run c.x (c.P*u)) (position c (3*k) u) r t

theorem byLength {m : Nat} (g : Allowed a b m)
    (h : Halts CTS.next p.marked (CTS.initial p.prog w) → Reaches e w r d a b m p) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔ decideBy e w r d a b p=true := by
  apply reduction
  intro ok
  obtain ⟨x,i,t,s,j,f,z,u,m,q,l⟩ := h ok
  have a1 : (Age.current p.prog w i).head?=some true :=
    ((x.mark (p:=p) (z.endState (x.start f))).mpr u).2
  exact ⟨x,i,t,j,f,z,u,fits a1 m g,by have := l.reach;omega⟩


theorem allMarked (g : 7*a<3*b)
    (h : Halts CTS.next p.marked (CTS.initial p.prog w) → Reaches e w r d a b 0 p) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔ decideBy e w r d a b p=true :=
  byLength (singleton.mpr g) h

theorem everyTail {m : Nat} (g : Allowed a b m)
    (q : c.x=e.row w) (f : c.E=launch 0 w)
    (z : Age.Run p.prog c 0 k u)
    (h : c.Mark p.prog.size p.mark.val (c.row u))
    (s : m<(Age.current p.prog w k).length) (l : stop e w r d a b<k) :
    ¬Responds (run c.x (c.P*u)) (position c (3*k) u) r (d+a*(c.P*u)/b) := by
  intro v
  have m1 : (Age.current p.prog w k).head?=some true :=
    ((c.mark (p:=p) (z.endState (c.start f))).mpr h).2
  exact Nat.not_le_of_lt l (bound (p:=p) q f z (fits m1 s g) (by have := v.reach;omega))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East.Speed
