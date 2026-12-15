import Rule30.CompassBellApertureSevenCircuitSchedule

/-!
Each of the ten stages has one main data instruction. Four more
instructions carry the control, its veto, the refreshed control and
the second XOR operand. Relative to a transit, all fourteen addresses
are independent of the total distance and transit number.
-/
namespace Rule30.Watched.Control.Seven.Edge.Duet.Loop
open ScanHead

abbrev Port := Fin 14

def stageAt (p : Port) : Slot := [0,1,2,3,4,4,4,5,5,6,7,8,8,9][p.val]!
def column (p : Port) : Nat := [29,28,23,18,14,16,17,15,16,16,15,15,17,16][p.val]!
def tickAt (p : Port) := delay (stageAt p).val

def operand (a b : Bool) (p : Port) :=
  match p.val with
  | 5 | 8 => !b
  | 6 => a && !b
  | 11 => !a
  | _ => output a b (stageAt p).val

def event (n : Nat) (p : Port) := time n+tickAt p
def indexAt (N n : Nat) (p : Port) := 15*(N-n-1)+column p

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem portValue (p : Port) (a b : Bool) :
    let t := entry (stageAt p) a b
    0<column p ∧ column p<t.span ∧ column p≤29 ∧ tickAt p<70 ∧
    t.word.testBit (column p)=operand a b p := by decide +revert +kernel

theorem portOrder (p q : Port) (h : p<q) :
    tickAt p<tickAt q ∨ tickAt p=tickAt q ∧ column p<column q := by decide +revert +kernel

theorem phaseAt (n : Nat) (p : Port) :
    Edge.phase (event n p)=Edge.phase (726+tickAt p) := by
  apply Fin.ext
  change (726+70*n+tickAt p)%7=(726+tickAt p)%7
  omega

theorem atPort (N n : Nat) (a b : Bool) (h : n<N) (p : Port) :
    run (flight N a b) (event n p) (1+↑(indexAt N n p))=operand a b p := by
  obtain ⟨_,l,_,_,e⟩ := portValue p a b
  have r := shifted n (N-n-1) a b
  rw [show n+1+(N-n-1)=N by omega] at r
  rw [r,FeedRail.moved,FeedRail.shift,
    show (1+↑(indexAt N n p)-↑(15*(N-n-1):Nat):Int)=1+↑(column p) by unfold indexAt;omega]
  exact (inspection n (stageAt p) a b (column p) l).trans e

theorem running (N : Nat) (a b : Bool) :
    ∃ t, Schedule (source N a b) (time N) t := by
  have q : ∀ i≤time N,¬alarm.fires (run (seed (source N a b)) i) := by
    intro i u
    rw [seedFlight]
    apply (natural N a b).2
    have e : 726<arrival a b := by cases a <;> cases b <;> decide
    unfold time at *;omega
  have g (j : Nat) (h : j<time N) : requested (source N a b) j=false := by
    have r : Live j (run (seed (source N a b)) j) :=
      ⟨naturalLeft (leading _).stable (fun k u => q _ (by omega)),q _ (by omega)⟩
    exact Bool.eq_false_iff.mpr (fun e => q (j+1) (by omega) ((nextAlarm r).mpr e))
  obtain ⟨t,_,v,_⟩ := ScanHead.schedule (source N a b) (time N) g
  exact ⟨t,v⟩

theorem limits {N n : Nat} (h : n<N) (p : Port) :
    16≤event n p ∧ event n p<time N := by
  have k := (portValue p false false).2.2.2.1
  unfold event time;omega

theorem atCommand {N : Nat} {a b : Bool} {t : Nat → Nat}
    (v : Schedule (source N a b) (time N) t) (n : Nat) (h : n<N) (p : Port) :
    Inside (source N a b) t (event n p) (indexAt N n p) (operand a b p) := by
  obtain ⟨l,u⟩ := limits h p
  obtain ⟨z,_,f,_⟩ := portValue p a b
  have w : (source N a b).length=126+15*N := List.length_ofFn
  have d := fits (source N a b)
  have e := (v _ u).2 l (indexAt N n p)
    (by unfold indexAt;omega) (by unfold extent indexAt;omega)
  rw [seedFlight,atPort N n a b h] at e
  exact e

end Rule30.Watched.Control.Seven.Edge.Duet.Loop
