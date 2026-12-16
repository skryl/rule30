import Rule30.FlareBobbinElevenResult

/-! Exact first missing high and first 00 on each diagnostic trajectory. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two.Eleven

open ForwardLoom.Bobbin.Fifo (Digit Tape scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {s : Memory} {n t i : Nat}

open Port (Rest firstPulse)
open Resend (opened)
open Resend.Train (packet)
open Resend.Rise (Chain sealedAt Neutral)
open Ruler (frame)
open Fast (Clock Top)
variable {k j : Nat}

/-- The edited orbit has an ordinary resting gate before the delayed alarm. -/
theorem gateAfter (n : Nat) {e r : Nat} (p : t+r=11*j) (h : j≤114) (l : r+4≤e) :
    Armed (run (cut n t e) r) (site (n+1)) := by
  have a := (track n h).1.ready.armed
  rw [←p] at a
  constructor
  · intro z hz
    rw [cut,Rounds.stable _ _ (by omega)]
    exact a.1 z hz
  rw [←a.2]
  apply Center.words_equal
  intro i hi
  rw [cut,Rounds.stable _ _ (by omega)]

/-- On a diagnostic trajectory, first 00 and first clock disagreement
are still directly observed at site 2. -/
def reading (f : Nat → Row) (j : Nat) :=
  11≤j ∧ f (j-11) 2=true ∧ f (j-1) 2=false ∧ f j 2=false ∧
    (∀ i,11≤i → i<j → f i 2=f (i-11) 2) ∧
    (∀ i,i+1<j → ¬(f i 2=false ∧ f (i+1) 2=false))

theorem editedClock (n : Nat) {k r e d u : Nat}
    (v : first (cut n t e) k) (p : t+r=11*j) (h : j≤110) (l : r+14≤e)
    (z : k=r+(d+2)) (w : u=29+t+k-1) :
    reading (edit n t e) u := by
  have b := gateAfter n p (by omega) (by omega : r+4≤e)
  let a := 29+t+r
  let y := run (cut n t e) r
  have q : first y (d+2) := by
    refine ⟨?_,?_⟩
    · rw [show y=run (cut n t e) r from rfl,←run_add,←z]
      exact v.1
    intro i hi
    rw [show y=run (cut n t e) r from rfl,←run_add]
    exact v.2 _ (by omega)
  have m : Column.Heartbeat.breaks y (d+1) := Column.Heartbeat.missing b q
  have c : Column.initialPair y d := (Column.time b).mpr q
  have early (i : Nat) (hi : i≤a+11) : edit n t e i 2=run (board n 1 11) i 2 := by
    rw [edit]
    split
    · rfl
    have r := Rounds.stable (x:=upper n 1 11) (i:=t) (n:=n+1) (e:=e)
      (i-(29+t)) 2 (by unfold a at hi;unfold site;omega)
    refine r.trans ?_
    rw [upper,←run_add,show 29+(t+(i-(29+t)))=i by omega]
  have late (i : Nat) (hi : a≤i) : edit n t e i 2=run y (i-a) 2 := by
    unfold y
    rw [edit,if_neg (by unfold a at hi;omega),←run_add,show r+(i-a)=i-(29+t) by
      unfold a at hi ⊢;omega]
  have ag : a+d+1=u := by unfold a;omega
  have de := m.1.1
  refine ⟨by omega,?_,?_,?_,?_,?_⟩
  · rw [late _ (by omega),show u-11-a=d+1-11 by omega]
    exact m.1.2.1
  · rw [late _ (by omega),show u-1-a=d by omega];exact c.1.1
  · rw [late _ (by omega),show u-a=d+1 by omega];exact m.1.2.2
  · intro i lo hi
    by_cases g : i≤a+11
    · rw [early _ g,early _ (by omega)]
      exact (Column.Heartbeat.missing (socket n 1 11).rest.ready.armed
        (show first (board n 1 11) (1348+26*n+1) by rw [show 1348+26*n+1=1349+26*n by omega];exact spatial n)).2 i lo (by unfold a at g;omega)
    rw [late _ (by omega),late _ (by omega),show i-11-a=i-a-11 by omega]
    exact m.2 _ (by omega) (by omega)
  intro i hi
  by_cases g : i<a
  · rw [early _ (by omega),early _ (by omega)]
    have old : Column.initialPair (board n 1 11) (1347+26*n) :=
      (Column.time (socket n 1 11).rest.ready.armed).mpr (by
        rw [show 1347+26*n+2=1349+26*n by omega]
        exact spatial n)
    exact old.2 _ (by unfold a at g;omega)
  rw [late _ (by omega),late _ (by omega),show i+1-a=i-a+1 by omega]
  exact c.2 _ (by omega)

theorem reads (n : Nat) :
    reading (edit n 100 166) (1535+26*n) ∧
    reading (edit n 236 302) (1414+26*n) :=
  ⟨editedClock n (r:=10) (j:=10) (d:=1395+26*n) (generatedDelay n)
    rfl (by decide) (by decide) (by omega) (by omega),
   editedClock n (r:=6) (j:=22) (d:=1142+26*n) (terminalDelay n)
    rfl (by decide) (by decide) (by omega) (by omega)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two.Eleven
