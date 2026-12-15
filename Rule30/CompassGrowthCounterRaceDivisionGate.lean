import Rule30.CompassGrowthCounterRaceDivisionMachine

/-!
Only the time of each local sample is scheduled. Every conditional
instruction has its branch read from the four-site socket in the
actual orbit. The write at site 5 only matters at a drain zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division
open Stop (detector)

def suffix (m y : Nat) :=
  if y=0 then [] else lastX m y :: probes (restart m y) (y/13)

theorem unfold_probes (m y : Nat) : probes m y=(m+y)::suffix m y := by
  rw [probes,suffix]
  split
  · rename_i h;rw [h,Nat.add_zero]
  rfl

structure Gate (p s m n : Nat) (ns : List Nat) (z : Row) : Prop where
  room : openAt p s m
  bound : m≤n
  ready : Ready p s (n::ns) z

abbrev Drain (p s m y : Nat) (z : Row) := Gate p s m (m+y) (suffix m y) z
abbrev Refill (p s m y : Nat) (z : Row) :=
  Gate p s (refill m y) (lastX m y) (probes (restart m y) (y/13)) z

def tickAt (p s i : Nat) := visit p i-s
def downIn (p s m : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => tickAt p s (m+i) + if (i+1)%13=0 then 2 else 1

def backIn (p s m y : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => tickAt p s (refill m y+13*i)+2

variable {p s m y n i k : Nat} {ns : List Nat} {z : Row}

theorem start (p y : Nat) :
    Drain p (meet p) 2 y (run (board p p (plan y)) (meet p)) := by
  refine ⟨begin_at p,by omega,?_⟩
  rw [←unfold_probes]
  exact install p _ (planned p y)

namespace Gate
variable (a : Gate p s m n ns z)
include a

theorem roomFor (h : m≤i) : s+45≤visit p i := by
  have f := a.room.2
  unfold visit at *;omega

theorem raw (l : m≤i) (u : i≤n) :
    let w := run z (tickAt p s i)
    zero w=decide (i=n) ∧ (∀ v,zero (Growth.replace w 5 v)=v) ∧
      (i=n → stop w=send (phase i) ∧ ∀ v,stop (Growth.replace w 4 v)=v) :=
  a.ready.raw (Nat.le_trans (by omega) (a.roomFor l)) u

theorem safe (h : k≤gap p s n) : ¬detector.fires (run z k) := by
  have f := a.roomFor a.bound
  rw [Stop.fires]
  exact a.ready.dark (by unfold gap at h;unfold finish at *;omega) (by omega)

theorem exit (e : send (phase n)=true) :
    detector.eventually (run z (gap p s n+1)) := by
  have f := a.roomFor a.bound
  refine ⟨8,?_⟩
  rw [←run_add,show gap p s n+1+8=visit p n-s+20 by unfold gap finish;omega]
  exact (Stop.fires _).mpr (a.ready.hot (by omega) e).1

end Gate

theorem down_time (a : Drain p s m y z) (i : Nat) :
    downIn p s m i < tickAt p s (m+i) := by
  have f := a.room.2
  cases i with
  | zero => rw [downIn];unfold tickAt visit;unfold visit at f;omega
  | succ i =>
    rw [downIn]
    unfold tickAt visit;unfold visit at f
    split <;> omega

theorem back_time (a : Refill p s m y z) (i : Nat) :
    backIn p s m y i < tickAt p s (refill m y+13*i) := by
  have f := a.room.2
  cases i <;> rw [backIn] <;> unfold tickAt visit <;> unfold visit at f <;> omega

theorem drain_read (a : Drain p s m y z) (q : i≤y) :
    let w := run z (tickAt p s (m+i))
    zero w=decide (i=y) ∧ (i=y → stop w=hit (phase i)) := by
  have g := a.raw (i:=m+i) (by omega) (by omega)
  exact ⟨g.1.trans (by simp),fun h => ((g.2.2 (by omega)).1).trans (flag a.room.1 i)⟩

theorem refill_read (a : Refill p s m y z) (q : i≤y/13) :
    zero (run z (tickAt p s (refill m y+13*i)))=decide (i=y/13) := by
  have f := a.raw (i:=refill m y+13*i) (by omega) (by unfold lastX;omega)
  rw [f.1,decide_eq_decide]
  unfold lastX;omega

theorem transfer (a : Drain p s m y z) (q : 0<y) (e : hit (phase y)=false) :
    Refill p (finish p (m+y)) m y (run z (gap p s (m+y))) := by
  have b := a.ready
  rw [suffix,if_neg (by omega)] at b
  have f := spaced a.room y
  rw [unfold_probes,Spaced,suffix,if_neg (by omega)] at f
  exact ⟨next_ok a.room y,by unfold lastX;omega,
    b.tail (by omega) f.2 ((flag a.room.1 y).trans e)⟩

theorem divide (a : Refill p s m y z) (h : alignment m) :
    Drain p (finish p (lastX m y)) (restart m y) (y/13) (run z (gap p s (lastX m y))) := by
  have q := reset_ok h p y
  have f := a.roomFor a.bound
  refine ⟨q,by omega,?_⟩
  rw [←unfold_probes]
  exact a.ready.tail (by omega) (spaced q _) (refill_cold h y)

theorem empty (a : Drain p s m 0 z) : Held (run z (gap p s (m+0))) 6 := by
  have f := a.roomFor a.bound
  have b := a.ready
  rw [suffix,if_pos rfl] at b
  have h := (b.tail (by omega) True.intro (cold a.room.1)).empty
  rw [show finish p (m+0)%11=6 by unfold finish visit base;omega] at h
  exact h

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division
