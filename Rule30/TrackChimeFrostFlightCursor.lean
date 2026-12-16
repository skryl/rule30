import Rule30.TrackChimeFrostFlightPace

/-! No appointment or stored moving band appears in the second
observer. Its inputs are just break positions, one per launch.
These positions and the cursor are unbounded external data. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

open HiddenTile.Ivy.Fifo (line)

theorem firstEvent (w : Word) (r n : Nat) (h : age w+n<2^r) :
    nextVisit (seed w) (depth r) n (2^r-age w) := by
  refine ⟨by omega,?_,?_⟩
  · rw [through,show age w+(2^r-age w)=2^r by omega]
    exact Nat.dvd_refl _
  intro u a b v
  have := Nat.le_of_dvd (show 0<age w+u by omega) ((through _ _ _).mp v)
  omega

theorem turns (w : Word) (r n h : Nat) (g : age w+n<2^r) (l : 0<h) :
    pace (seed w) (depth r) n (2*h+1) (n+(2*h+1)*2^r) := by
  let a := 2^r-age w
  let b := a+2^r
  let c := b+h*2^r
  let z := (a:Int)-↑n
  let y := z-(↑c-↑b)
  have s := firstEvent _ _ _ g
  have f := nextAt _ _ _ s.2.1
  have j := (clocked w r _ h f.2.1).1
  refine .inr ⟨h,a,b,c,z,y,l,rfl,s,f,j,?_⟩
  have p := Nat.le_mul_of_pos_left (2^r) l
  have u : 0<age w := by unfold age;omega
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2]
  simp only [distance,Int.mul_one,Int.mul_neg,Int.zero_add]
  unfold y z c b a
  omega

def timed (x : Row) (s t n k m : Nat) :=
  ∃u,pace x t n k u ∧ firstPass x u s m

theorem uniqueTime {x : Row} {s t n k u v : Nat} (a : timed x s t n k u) (b : timed x s t n k v) :
    u=v := by
  obtain ⟨i,e,c⟩ := a
  obtain ⟨j,f,d⟩ := b
  have := paceUnique e f
  subst j
  exact uniquePass c d

variable (p : CTS.Program) (w : Word)

theorem timedSelection (i : Nat) (g : line p w i≠[]) :
    pace (seed w) (tail p w i) (tick p w i 0) (Snap.pack (send p w i))
      (tick p w i (Snap.pack (send p w i))) := by
  rcases digits (send p w i) with e|⟨h,l,e⟩
  · exact .inl ⟨e,by rw [e]⟩
  have a := restoredAge p w i 0
  have b := restoredAge p w i (2*h+1)
  rw [due,Nat.zero_mul,Nat.add_zero] at a
  rw [due,period] at b
  have m : age w+tick p w i 0<2^height p w i := by
    rw [a,←period,date,Snap.beginTime,spacing,Drum.tail]
    exact Nat.mul_lt_mul_of_pos_right (digitGap _ g) (Nat.two_pow_pos _)
  rw [tail,e,show tick p w i (2*h+1)=tick p w i 0+(2*h+1)*2^height p w i by omega]
  exact turns _ _ _ _ m l

theorem cursorExact : Exact timed p w := by
  intro i g m
  have y : timed (seed w) (site p w i) (tail p w i) (tick p w i 0)
      (Snap.pack (send p w i)) (tick p w (i+1) 0) :=
    ⟨_,timedSelection _ _ _ g,(regenerate p w i g).1⟩
  exact ⟨fun a => uniqueTime a y,fun h => by rw [h];exact y⟩

theorem cursorCorrect :
    fires timed p (seed w) ↔ Halts CTS.next CTS.halted (CTS.initial p w) :=
  exactReader _ _ _ (cursorExact _ _)

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem cursorUniversal :
    fires timed Penta.Fixed.source (seed (Penta.Fixed.input q s)) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (cursorCorrect Penta.Fixed.source (Penta.Fixed.input q s)).trans (Penta.Fixed.correct q s)

end Rule30.TrackChime.Frost.Flight
