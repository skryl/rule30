import Rule30.CompassQueueFlareFocus

/-! A selected genuine head test with all earlier openings
excluded. The key installation uses the strobe and address.
Detection requires only the stationary four-cell word. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus
open Fast (Clock)
open Pulse (Word)
open CTS (Program Config)
open Plan (Target)

variable {c : Clock} {n j k : Nat} {w : Word}

theorem unique (c : Clock) (n j t : Nat) :
    Key.event (run (board c n j) t) ↔ t=c.P*n := by
  constructor
  · rintro ⟨a,b,g⟩
    exact (Key.unique (Key.starting (base c n j)) g (opening c n j)).1
  rintro rfl
  exact ⟨_,_,opening ..⟩

theorem guarded (c : Clock) (n j : Nat) (u : Nat) (l : u≤c.P*n) :
    ¬Prefix.alarm.fires (run (board c n j) u) := by
  rw [Prefix.fires]
  exact (Key.clear (Key.starting (base c n j)) (opening c n j) l).1

theorem input (c : Clock) (n j : Nat) :
    run (board c n j) (c.P*n) (Key.tap (station (c.P*n)))=c.row n (c.tap (j+1)) := by
  rw [retained _ _ _ _ _ (by unfold pos;omega),Clock.row,Ruler.frame]
  congr 1
  unfold shift pos
  omega

theorem detects (e : c.E+n=launch j w) :
    rings (board c n j) ↔ w.head?=some true := by
  rw [Key.exact (Key.starting (base c n j)) (opening c n j),input,Key.head e]

theorem firstAlarm (e : c.E+n=launch j w) (p : w.head?=some true) :
    first (board c n j) (315+209*(c.P*n)) := by
  rw [show 315+209*(c.P*n)=c.P*n+3+26*(station (c.P*n)+2) by unfold station;omega]
  exact Key.sent (Key.starting (base c n j)) (opening c n j) (by rw [input,Key.head e];exact p)

theorem flip (e : c.E+n=launch j w) :
    rings (Copy.flip (run (board c n j) (c.P*n)) (Key.tap (station (c.P*n)))) ↔
      w.head?≠some true := by
  rw [Key.diagnostic (Key.starting (base c n j)) (opening c n j),detects e]

theorem calibration (h : c.P=2^k) (n j : Nat) :
    Key.polarity (clock c n j k h) j=Key.polarity c j := by
  rw [Key.polarity,Key.polarity,selected n j h,rows n j h _ _ (Int.le_refl _),
    show pos c n+shift c n j=c.tap (j+1) by unfold shift;omega]
  rfl

theorem aligned (h : c.P=2^k) (n j : Nat) : Key.Aligned (clock c n j k h) n j := by
  refine ⟨station (c.P*n),?_,?_⟩
  · rw [selected n j h,pos,show (clock c n j k h).P=c.P from rfl,Int.sub_add_cancel]
  rw [calibration h]
  exact opening ..

theorem loaded (h : c.P=2^k) (n j : Nat) {p : Program} (g : c.Loaded p) :
    (clock c n j k h).Loaded p :=
  (table n j h _).trans g

theorem enabled (h : c.P=2^k) (n j : Nat) {p : Program} (g : c.Enabled p) :
    (clock c n j k h).Enabled p :=
  (table n j h _).trans g

theorem qualified (h : c.P=2^k) {p : Target} {s : Config p.prog}
    (e : c.E+n=launch j s.tape) (g : s.phase=p.mark) (v : s.phase=Queue.phase p.prog j) :
    let q := clock c n j k h
    q.State s n ∧
    (Prefix.alarm.eventually q.x ↔ p.marked s)
      ∧ (q.Mark p.prog.size p.mark.val (q.row n) ↔ p.marked s) := by
  dsimp only
  have a : (clock c n j k h).State s n := by
    refine ⟨j,?_,e⟩
    exact v
  exact ⟨a,Key.qualified (Key.starting (base c n j)) e g (aligned h n j),
    ((clock c n j k h).mark (p:=p) a).symm⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus
