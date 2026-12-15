import Rule30.CompassQueueFlareBeaconWrite

/-! Change a generated tail cell at the start of the third
command. The diagnostic orbit agrees on the entire detector
through every earlier tick. The data bit then changes, and every
marked parse is excluded even with arbitrary damage farther west. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
open Fast (Clock precision digit)
open Pulse (Word)
open Ruler (frame)

private theorem reference (c : Clock) (j : Nat) (v : Word) (r : Nat)
    (a : r≤precision j v) :
    (c.E+c.offset (launch j v) (precision j v))%2^r=launch j v%2^r := by
  rw [c.offset_age]
  obtain ⟨b,g⟩ := Nat.pow_dvd_pow 2 a
  rw [g,Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem lost {c : Clock} {n : Nat} {w : Word} {x : Row}
    (e : c.E+n=launch 9 (true::w)) (h : Rightmost x (c.row n) (c.tap 10)) :
    ¬c.Mark 4 3 x := by
  rintro ⟨j,u,a,p⟩
  let v := true::u
  let m := c.offset (launch j v) (precision j v)
  have z : ∀ i>c.tap (precision j v), i≤c.d → x i=c.row m i := (c.band ..).mp p
  have l : 9≤j := by omega
  have d : 11≤precision j v := by unfold precision;omega
  have y : c.matchesAt (c.row n) (c.row m) 10=true := by
    rw [c.band]
    intro i b g
    exact (h.2 i b).symm.trans
      (z i (Int.lt_trans (c.decreasing (show 10<precision j v by omega)) b) g)
  have r := (c.residue ..).mp y
  have r : (c.E+n)%2^10=(c.E+m)%2^10 := by rw [←Nat.add_mod_mod,r,Nat.add_mod_mod]
  rw [e,show (c.E+m)%2^10=launch j v%2^10 from reference c j v _ (by omega)] at r
  have eq : j=9 := by
    apply Decidable.byContradiction
    intro q
    have t : 2^10 ∣ launch j v := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (aligned ..)
    rw [show launch 9 (true::w)%2^10=512 from digit 9 _,Nat.mod_eq_zero_of_dvd t] at r
    contradiction
  subst j
  have g : c.check (c.row n) (launch 9 v) 11=true := by
    rw [c.test,e,show launch 9 (true::w)%2^11=_ from Key.digits 9 _,
      show launch 9 v%2^11=_ from Key.digits 9 _];rfl
  have o : c.check (c.row m) (launch 9 v) 11=true :=
    (c.test ..).mpr (reference c _ _ _ d)
  have u : c.tap 10≤c.d := by unfold Clock.tap;omega
  have q := ((c.band ..).mp g _ (c.decrease 10) u).trans
    ((c.band ..).mp o _ (c.decrease 10) u).symm
  exact h.1 ((z _ (c.decreasing (show 10<precision 9 v by omega)) u).trans q.symm)

variable (k : Nat)

def lag := 128+8192*Queue.body (zeros k)
def edit := Copy.flip (run (board k true) 6930) (pos k+6930)

theorem placedEdit : 6930+lag k=ticks k := by unfold lag ticks;omega

theorem track (u : Nat) : Rightmost (run (edit k) u)
    (run (board k true) (6930+u)) (pos k+6930+↑u) := by
  rw [run_add]
  apply Rightmost.after
  constructor
  · rw [edit];simp [Copy.flip]
  intro i l
  rw [edit,Copy.flip,if_neg (by omega)]

theorem originalTail :
    (clock k true).parse ((clock k true).row 3465) 6 [true,true]=true ∧
    (clock k true).tap 10+↑(6930:Nat)=pos k+6930 :=
  ⟨(directWrites k).2.2.2.1,by rw [generated];rfl⟩

theorem early (u : Nat) (l : u<lag k) (i : Int) (g : 6≤i) :
    run (edit k) u i=run (board k true) (6930+u) i := by
  exact (track k u).2 i (by unfold pos;have := placedEdit k;omega)

theorem hit : Rightmost (run (edit k) (lag k)) (run (board k true) (ticks k)) 6 := by
  have z := track k (lag k)
  rw [placedEdit,show pos k+6930+↑(lag k)=6 by unfold pos;have := placedEdit k;omega] at z
  exact z

theorem quiet (u : Nat) (l : u≤lag k) : ¬alarm.fires (run (edit k) u) := by
  rcases Nat.lt_or_eq_of_le l with h|rfl
  · intro g
    apply before k true (6930+u) (by have := placedEdit k;omega)
    intro i
    rw [←early k u h _ (by change 6≤(6:Int)+↑i.val;omega)]
    exact g i
  intro g
  have w : run (edit k) (lag k) 6=true := g ⟨0,by decide⟩
  exact (hit k).1 (w.trans (data k true).symm)

theorem disarmed :
    ¬(clock k true).Mark 4 3 (fun i => run (edit k) (lag k) (i+↑(ticks k))) := by
  apply lost (n:=count k true) (w:=zeros k) (age k true)
  rw [endFrame,generated]
  constructor
  · dsimp only
    rw [frame,show pos k+↑(ticks k)=6 by unfold pos;omega]
    exact (hit k).1
  intro i g
  exact (hit k).2 _ (by unfold pos at g;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
