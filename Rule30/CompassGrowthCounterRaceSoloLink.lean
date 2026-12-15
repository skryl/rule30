import Rule30.CompassGrowthCounterRaceSoloClock

/-!
Decision-time coupling of the one-head station to the
four-tap station. Source labels and the two external
positions on the right side are proof data only.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
open Chase (Spare Order Action go tail)

variable {p s m y i u v : Nat} {r : Option (Fin 13)} {z : Row}

inductive Link (p : Nat) : Label p → Spare → Head → Chase.Pair → Row → Prop where
  | check (x y i : Nat) (a : i≤p) (b : i≤x) :
      Link p (.check (idx p i)) 0 dock Chase.dock
        (run (board p x (plan y)) (Cancel.meet i))
  | down {s m y : Nat} {r : Option (Fin 13)} {z : Row} (a : Pass p s m y r z)
      (i : Nat) (b : i≤y) :
      Link p (drain p y i).pc 0 (drainAt y i) (Chase.drainAt i) (run z (visit p (m+i)))
  | upX {s m y : Nat} {r : Option (Fin 13)} {z : Row} (a : Pass p s m y r z)
      (i : Nat) (b : i<y) (c : (i+1)%13=0) :
      Link p .upX 0 (writeAt y i) (Chase.writeAt i) (run z (visit p (m+i)+1))
  | reload {s m y : Nat} {r : Option (Fin 13)} {z : Row} (a : Pass p s m y r z)
      (h : 0<y) (q : hit (phase y)=false) (i : Nat) (b : i≤y/13) :
      Link p (Sum.back p y i).pc 0 (readAt y i) (Chase.readAt (y/13) i) (run z (date p m y i))
  | upY {s m y : Nat} {r : Option (Fin 13)} {z : Row} (a : Pass p s m y r z)
      (h : 0<y) (q : hit (phase y)=false) (i : Nat) (b : i<y/13) :
      Link p (give p y i).pc 0 (giveAt y i) (Chase.giveAt (y/13) i) (run z (date p m y i+1))
  | tune {s m y : Nat} {r : Option (Fin 13)} {z : Row} (a : Pass p s m y r z)
      (h : 0<y/13) (q : hit (phase y)=false) (i : Nat) (b : i<width y) :
      Link p (Sum.tune p y i).pc (Chase.tail y) dock Chase.dock (run z (correction p m y i))
  | stop (h : Head) (a : Chase.Pair) (w : Row) : Link p .stop 0 h a w
  | more (h : Head) (a : Chase.Pair) (w : Row) : Link p .bonus 0 h a w

variable {pc : Label p} {e : Spare} {h : Head} {a : Chase.Pair} {o : Order p}

def issue (pc : Label p) (e : Spare) (h : Head) (z : Row) :=
  Chase.route p (Chase.taps z) (here h) e pc

def arrive (o : Order p) (h : Head) (z : Row) := roam (command o.act h) z o.ticks

def Follow (o : Order p) (h : Head) (a : Chase.Pair) (z : Row) :=
  Link p o.pc o.save (arrive o h z) (Chase.arriveTeam o a) (run z o.ticks)

def Advances (pc : Label p) (e : Spare) (h : Head) (a : Chase.Pair) (z : Row) :=
  Follow (Chase.issue pc e a z) h a z

theorem between (b : u+o.ticks=v)
    (f : Link p o.pc o.save (arrive o h (run z u)) (Chase.arriveTeam o a) (run z v)) :
    Follow o h a (run z u) := by
  rw [Follow,←run_add,b];exact f

theorem Link.sameOrder (f : Link p pc e h a z) :
    issue pc e h z=Chase.issue pc e a z := by
  rw [issue,Chase.issue]
  cases f with
  | down g i b => simp only [drain];split <;> rfl
  | reload g l q i b => rw [sees b,Chase.sees b]
  | tune g l q i b => simp only [Sum.tune,adjustPC];split <;> rfl
  | _ => rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
