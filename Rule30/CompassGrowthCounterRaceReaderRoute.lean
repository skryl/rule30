import Rule30.CompassGrowthCounterRaceReaderReduce

/-!
Four observations from ten consecutive fixed sites, plus a finite
program label. No input amounts, elapsed time or pass count are
parameters to the delay choice. A terminal label parks the reader.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader
open Stop (detector)

structure Pins where
  emptyX : Bool
  limitX : Bool
  empty : Bool
  flag : Bool
  deriving DecidableEq, Repr

def sense (z : Row) : Pins := ⟨z 13,step z 7,zero z,Feedback.stop z⟩

def route (p : Nat) : Label p → Pins → Label p × Nat
  | .check i, v =>
    if v.emptyX then (if v.limitX then (.first,157) else (.stop,1))
    else if v.limitX then (.stop,1) else (.check (idx p (i.val+1)),286)
  | .first, v => if v.empty then (.bonus,12) else (.down (phase 1),11)
  | .down r, v =>
    if v.empty then (if v.flag then (.stop,12) else (.reload,11*(26-r.val)))
    else if (r.val+1)%13=0 then (.upX,1) else (.down (advance r),11)
  | .upX, _ => (.down (phase 0),10)
  | .reload, v => if v.empty then (.first,143) else (.upY,1)
  | .upY, _ => (.reload,142)
  | .bonus, _ => (.bonus,1)
  | .stop, _ => (.stop,1)
  | .grow q, _ => (.grow q,1)

def dispatch (p : Nat) (q : Label p) (z : Row) := route p q (sense z)
def terminal (p : Nat) (q : Label p) := q=.stop

theorem local_input {x y : Row} (h : ∀ j,4≤j → j≤13 → x j=y j) : sense x=sense y := by
  have e (z : Row) : sense z=⟨z 13,localRule (z 6) (z 7) (z 8),
      !localRule (z 5) (z 6) (z 7),!localRule (z 4) (z 5) (z 6)⟩ := rfl
  rw [e,e,h _ (by decide) (by decide),h _ (by decide) (by decide),h _ (by decide) (by decide),
    h _ (by decide) (by decide),h _ (by decide) (by decide),h _ (by decide) (by decide)]

theorem bounded (p : Nat) (q : Label p) (v : Pins) :
    0<(route p q v).2 ∧ (route p q v).2≤286 := by
  cases q <;> rw [route] <;> repeat' first | split | (dsimp only;omega)

def Soon (z : Row) := ∃ d≤33,Queue.Flare.first z d

inductive At (p : Nat) : State p → Row → Prop where
  | check (x y i : Nat) (a : i≤p) (b : i≤x) :
      At p (test p i (x-i) y) (run (board p x (plan y)) (meet i))
  | down {s m y : Nat} {z : Row} (a : Drain p s m y z) (i : Nat) (b : i≤y) :
      At p (drain p y i) (run z (tickAt p s (m+i)))
  | upX {s m y : Nat} {z : Row} (a : Drain p s m y z) (i : Nat) (b : i<y) (c : (i+1)%13=0) :
      At p (extra p y i) (run z (tickAt p s (m+i)+1))
  | reload {s m y : Nat} {z : Row} (a : Refill p s m y z) (u : alignment m)
      (i : Nat) (b : i≤y/13) :
      At p (back p (y/13) i) (run z (tickAt p s (refill m y+13*i)))
  | upY {s m y : Nat} {z : Row} (a : Refill p s m y z) (u : alignment m)
      (i : Nat) (b : i<y/13) :
      At p (give p (y/13) i) (run z (tickAt p s (refill m y+13*i)+1))
  | stop (x y : Nat) {z : Row} (a : Soon z) : At p (done p x y) z
  | more {z : Row} (h : ¬detector.eventually z) : At p (bonus p) z

def Shift {p : Nat} (c : State p) (z : Row) (d : Nat) :=
  At p c (run z d) ∧ ∀ j<d,¬detector.fires (run z j)

def Took {p : Nat} (q : Label p) (z : Row) (c : State p) :=
  ∃ d, dispatch p q z=(c.pc,d) ∧ Shift c z d

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader
