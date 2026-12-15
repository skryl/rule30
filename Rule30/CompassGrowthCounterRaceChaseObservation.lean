import Rule30.CompassGrowthCounterRaceChaseStation

/-!
Decision-time invariant. Each clause ties a finite control
label, the two physical head positions and the actual row to
an ordinary machine state. The state values appear in the
proof only.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
open Stop (detector)

def Offset (n : Nat) := n=8 ∨ n=22 ∨ n=33
def First (w : Row) (n : Nat) := detector.fires (run w n) ∧
  ∀ t<n,¬detector.fires (run w t)
def Soon (w : Row) := ∃ t,Offset t ∧ First w t

theorem firstAfter {w : Row} {n u v : Nat} (g : Queue.Flare.first w n)
    (e : u+v=n) : First (run w u) v := by
  refine ⟨?_,?_⟩
  · rw [←run_add,e,Stop.fires];exact g.1
  intro t l
  rw [←run_add,Stop.fires]
  exact g.2 _ (by omega)

inductive At (p : Nat) : State p → Pair → Spare → Row → Prop where
  | check (x y i : Nat) (a : i≤p) (b : i≤x) :
      At p (test p i (x-i) y) dock 0 (run (board p x (plan y)) (Cancel.meet i))
  | down {s m y : Nat} {r : Option (Fin 13)} {z : Row} (a : Pass p s m y r z)
      (i : Nat) (b : i≤y) :
      At p (drain p y i) (drainAt i) 0 (run z (visit p (m+i)))
  | upX {s m y : Nat} {r : Option (Fin 13)} {z : Row} (a : Pass p s m y r z)
      (i : Nat) (b : i<y) (c : (i+1)%13=0) :
      At p (extra p y i) (writeAt i) 0 (run z (visit p (m+i)+1))
  | reload {s m y : Nat} {r : Option (Fin 13)} {z : Row} (a : Pass p s m y r z)
      (h : 0<y) (q : hit (phase y)=false) (i : Nat) (b : i≤y/13) :
      At p (Sum.back p y i) (readAt (y/13) i) 0 (run z (date p m y i))
  | upY {s m y : Nat} {r : Option (Fin 13)} {z : Row} (a : Pass p s m y r z)
      (h : 0<y) (q : hit (phase y)=false) (i : Nat) (b : i<y/13) :
      At p (give p y i) (giveAt (y/13) i) 0 (run z (date p m y i+1))
  | tune {s m y : Nat} {r : Option (Fin 13)} {z : Row} (a : Pass p s m y r z)
      (h : 0<y/13) (q : hit (phase y)=false) (i : Nat) (b : i<width y) :
      At p (Sum.tune p y i) dock (tail y) (run z (correction p m y i))
  | stop (x y : Nat) {team : Pair} {z : Row} (h : Soon z) : At p (done p x y) team 0 z
  | more {team : Pair} {z : Row} (h : Held z 6) : At p (bonus p) team 0 (run z 1)

def Move {p : Nat} (c : State p) (a : Pair) (o : Order p) (z : Row) :=
  o.pc=c.pc ∧ At p c (arriveTeam o a) o.save (run z o.ticks) ∧
    ∀ t<o.ticks,¬detector.fires (run z t)

def Advances {p : Nat} (c : State p) (t : Pair) (k : Spare) (z : Row) :=
  Move (Two.step (program p) c) t (issue c.pc k t z) z

variable {p s m y i u v : Nat} {r : Option (Fin 13)} {z : Row}

theorem between {c : State p} {a : Pair} {o : Order p} (l : o.pc=c.pc)
    (b : u+o.ticks=v) (f : At p c (arriveTeam o a) o.save (run z v))
    (d : ∀ t,u≤t → t<v → ¬detector.fires (run z t)) : Move c a o (run z u) := by
  refine ⟨l,?_,?_⟩
  · rw [←run_add,b];exact f
  intro t h
  rw [←run_add];exact d _ (by omega) (by omega)

theorem inside (b : Pass p s m y r z) {c : State p} {a : Pair} {o : Order p}
    (l : o.pc=c.pc) (d : u+o.ticks=v) (t : s≤u) (e : v≤finish p (m+y)+1)
    (f : At p c (arriveTeam o a) o.save (run z v)) : Move c a o (run z u) :=
  between l d f (fun _ _ _ => b.safe (by omega) (by omega))

theorem after (b : Pass p s m y r z) (q : hit (phase y)=false)
    {c : State p} {a : Pair} {o : Order p}
    (l : o.pc=c.pc) (d : u+o.ticks=v) (t : s≤u) (e : v≤visit p (origin m y))
    (f : At p c (arriveTeam o a) o.save (run z v)) : Move c a o (run z u) :=
  between l d f (fun _ _ _ => b.dark q (by omega) (by omega))

theorem pins (b : Pass p s m y r z) (h : i≤y) :
    let w := run z (visit p (m+i))
    w 5=decide (i=y) ∧ (i=y → w 4=hit (phase i)) := by
  have g := b.stage.roomFor (i:=m+i) (by omega)
  have f := b.stage.ready.pins (i:=m+i) (by omega) (by omega)
  rw [look,←run_add,Nat.add_sub_of_le (by omega)] at f
  exact ⟨f.2.1.trans (by simp),fun _ =>
    f.1.trans (by rw [decide_eq_true (by omega),Bool.true_and,flag b.stage.room.1])⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
