import Rule30.CompassGrowthCounterRacePairTagShiftColumnResult

/-!
An edit at site 11 does not edit any sample of the receiver.
The eleven-sample windows that cross the edit still identify
exactly the right commands. Heads are assigned to their original
read ticks even when reporting follows the edit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Column
open Guard (splice)

def releaseWord (p : Nat) :=
  if p<22 then beforeTurn .marker (22-p) else cyclic (p-22)

def warmed (r : Nat → Row) : Signal := fun t => column r (93+t)
def highLine (n k : Nat) := warmed (add n (block k))
def lowLine (n k : Nat) := warmed (remove n k)
def changeTick (k : Nat) := opening k+4

variable {n k t i j : Nat}

private theorem crossing (d : Fin 10) : regular releaseWord (21-d.val) := by
  unfold regular;decide +revert +kernel

theorem switch_date (k : Nat) :
    issue (2*block k)=change (k+1) ∧ 93+changeTick k=issue (2*block k) := by
  exact ⟨gate_slot _,by unfold issue slot changeTick opening;omega⟩

theorem low_regular (h : k≤n) (l : t<lastStart n) :
    regular (column (remove n k)) t := by
  have u := (switch_date k).1
  by_cases e : change (k+1)≤t
  · refine match_at (g:=line (dry n)) (u:=t) ?_ rfl (dry_regular l)
    intro j _
    rw [column,(switch h (by omega : issue (2*block k)≤t+j)).2];rfl
  by_cases b : t+10<change (k+1)
  · refine match_at (g:=line (wet n k)) (u:=t) ?_ rfl ((marker h).clock t)
    intro j f
    dsimp only [column,remove]
    rw [splice,if_pos (by omega)];rfl
  let d := change (k+1)-t
  have m : 1≤d ∧ d≤10 := by unfold d;omega
  have r : regular releaseWord (22-d) := by
    have f := crossing ⟨d-1,by omega⟩
    dsimp only at f
    rw [show 21-(d-1)=22-d by omega] at f
    exact f
  have p := (marker h).start
  apply match_at (u:=22-d) _ (by unfold d;omega) r
  intro j a
  rw [releaseWord]
  by_cases o : t+j<change (k+1)
  · have q : column (remove n k) (t+j)=line (wet n k) (t+j) := by
      dsimp only [column,remove]
      rw [splice,if_pos (by omega)];rfl
    rw [if_pos (by unfold d;omega),q,(marker h).pre _ o,
      show 22-(22-d+j)=change (k+1)-(t+j) by unfold d;omega]
  rw [if_neg (by unfold d;omega),column,(switch h (by omega : issue (2*block k)≤t+j)).2]
  change line (dry n) (t+j)=_
  rw [start_bit (by
    unfold change at e;unfold Scan.Early.endAt amount;omega),cyclic,cyclic]
  apply Queue.Flare.same
  unfold d;omega

theorem high_gate (h : k≤n) (t : Nat) : gate (highLine n k) t=order t := by
  have p := zero (n:=n) (j:=block k) (by unfold block;omega)
  rw [(translate (f:=highLine n k) (g:=column (add n (block k))) (u:=93) (fun _ => rfl) t).1,
    (p.clock _).1,regular_order]

theorem high_silent (h : k≤n) : quiet (highLine n k) := by
  have p := zero (n:=n) (j:=block k) (by unfold block;omega)
  intro t
  rw [(translate (f:=highLine n k) (g:=column (add n (block k))) (u:=93) (fun _ => rfl) t).2]
  exact p.silent _

theorem low_gate (h : k≤n) (l : t<close n) : gate (lowLine n k) t=order t := by
  rw [(translate (f:=lowLine n k) (g:=column (remove n k)) (u:=93) (fun _ => rfl) t).1,
    (low_regular h (by rw [←start_date];omega)).1,regular_order]

theorem low_first (h : k≤n) : first (lowLine n k) (close n+7) := by
  have q (u : Nat) :
      gate (lowLine n k) u=gate (column (remove n k)) (93+u) ∧
      four (lowLine n k) u=four (column (remove n k)) (93+u) :=
    translate (u:=93) (fun _ => rfl) _
  have a : changeTick k<close n := by unfold changeTick opening close block;omega
  constructor
  · apply (ringing _ _).mp
    rw [(q _).1,start_date]
    have e : gate (column (remove n k)) (lastStart n)=gate (line (dry n)) (lastStart n) := by
      refine (agreement ?_).1
      intro j _
      rw [column,(switch h (by
        rw [←(switch_date k).2,←start_date];omega : issue (2*block k)≤lastStart n+j)).2]
      rfl
    rw [e,end_window]
  intro t l
  rw [(q _).2]
  by_cases b : t<close n
  · exact (low_regular h (by rw [←start_date];omega)).2
  have f : 7≤t := by unfold close block at b;omega
  rw [show 93+t=93+(t-7)+7 by omega]
  exact prior (low_regular h (by rw [←start_date];omega))

theorem head_switch (h : k≤n) (t : Nat) :
    headBit (highLine n k) t=
      (if t<opening k then headBit (signal (finite n)) t else headBit (signal (extra n k)) t) ∧
    headBit (lowLine n k) t=
      (if t<opening k then headBit (signal (extra n k)) t else headBit (signal (finite n)) t) := by
  have a := (switch_date k).2
  unfold changeTick at a
  repeat' rw [head_at]
  unfold highLine lowLine warmed signal line column
  rw [warm_dry,warm_wet h,←run_add,←run_add]
  by_cases e : t<opening k
  · rw [if_pos e,if_pos e,add,splice,if_pos (by omega)]
    dsimp only [remove]
    rw [splice,if_pos (by omega)]
    exact ⟨rfl,rfl⟩
  have b := switch h (by omega : issue (2*block k)≤93+(t+4))
  rw [if_neg e,if_neg e,b.1,b.2]
  exact ⟨rfl,rfl⟩

private theorem same_read {f g : Signal} (h : gate f t=gate g t)
    (a : headBit f t=headBit g t) : receive f t=receive g t := by
  rw [receive,receive,h,a]

theorem high_trace (h : k≤n) (t : Nat) :
    receive (highLine n k) t=
      (if t<opening k then expected (finite n) t else expected (extra n k) t) := by
  have a := (head_switch h t).1
  by_cases l : t<opening k
  · have q : t<close n := by unfold opening block at l;unfold close block;omega
    rw [if_pos l] at a ⊢
    exact (same_read ((high_gate h t).trans (dry_gate q).symm) a).trans
      (finite_trace (Nat.le_of_lt q))
  rw [if_neg l] at a ⊢
  exact (same_read ((high_gate h t).trans (wet_gate h t).symm) a).trans (live_trace h t)

theorem low_trace (h : k≤n) (l : t≤close n) :
    receive (lowLine n k) t=
      (if t<opening k then expected (extra n k) t else expected (finite n) t) := by
  have a := (head_switch h t).2
  by_cases b : t<opening k
  · have q : t<close n := by unfold opening block at b;unfold close block;omega
    rw [if_pos b] at a ⊢
    exact (same_read ((low_gate h q).trans (wet_gate h t).symm) a).trans (live_trace h t)
  rw [if_neg b] at a ⊢
  have m : gate (lowLine n k) t=gate (signal (finite n)) t := by
    by_cases e : t=close n
    · rw [e,empty_gate];exact (ringing _ _).mpr (low_first h).1
    rw [low_gate h (by omega),dry_gate (by omega)]
  exact (same_read m a).trans (finite_trace l)

end Column

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
