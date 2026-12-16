import Rule30.WatchHeadCanalTwinNorResult

/-! Replacing either or both live cells at any completed round
changes the subsequent register computation. The alarm is still
monitored from the initial tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor
open Rule30.CyclicScan
open Twin (Station Bits Code stack)
open ForwardLoom.Braid (view edit)
open TwinGate.Line (Answers)
set_option Elab.async false

def replace (x : Row) (d : Int) (w : Bits) := edit (edit x (d+10) w.1) (d+6) w.2

def splice (x : Row) (j : Nat) (a : Row) (t : Nat) :=
  if t<duration j then run x t else run a (t-duration j)

def replay (x : Row) (k n j : Nat) (w : Bits) :=
  splice x j (replace (run x (duration j)) (location k n j) w)

variable {x a : Row} {d : Int} {p : Code} {z : Bits} {i j k n r : Nat}

theorem Prepared.change (h : Prepared x d p r k z) (w : Bits) :
    Prepared (replace x d w) d p r k w := by
  have m : view (replace x d w) d=edit (edit (view x d) 10 w.1) 6 w.2 := by
    funext i
    simp [replace,view,edit]
  rw [Prepared,m]
  exact (Twin.Station.high h w.1).low w.2

theorem replaced (p : Code) (z w : Bits) (e : Row) (k n : Nat) (g : j≤k) :
    let x := install p z e k n
    Prepared (replace (run x (duration j)) (location k n j) w) (location k n j) p j (k-j) w := by
  have h := ((mounted p z e k n).follow g).change w
  rw [Nat.zero_add] at h
  exact h

theorem later (x a : Row) (j i : Nat) : splice x j a (duration j+i)=run a i := by
  rw [splice,if_neg (by omega),Nat.add_sub_cancel_left]

theorem joined (u : Lower (run x (duration k)) (source (duration k) n) 11)
    (v : Ready (run a (duration (k-j))) (source (duration k) n) z) (g : j≤k) :
    Finished (splice x j a) (duration k) n z := by
  have m : duration k=duration j+duration (k-j) := by unfold duration;omega
  have same : splice x j a (duration k)=run a (duration (k-j)) := by rw [m,later]
  refine ⟨?_,by rw [same];exact v,?_⟩
  · intro i l
    by_cases b : i<duration j
    · rw [splice,if_pos b];exact priorSafe u (by omega)
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b)
    rw [later]
    have h := rewind v.1 (i:=q) (by omega)
    let c := duration j+q+13*n+12
    rw [show source (duration k) n-41*↑(duration (k-j)-q:Nat)=41*↑(c+1:Nat) by
      unfold source links c;omega] at h
    have r := TwinGate.Line.reach h (c+1)
    have f := h.far c
    rw [Int.sub_self] at r f
    exact ⟨r.phase (by unfold c;omega),f⟩
  intro i
  rw [same,m,Nat.add_assoc,later,run_add]

theorem restart (p : Code) (z w : Bits) (e : Row) (k n : Nat) (g : j≤k) :
    let y := replay (install p z e k n) k n j w
    (∀i≤k-j,Shown (y (duration (j+i))) (location k n (j+i)) (Twin.eval p j w i)) ∧
    Answers y (accepts (Twin.eval p j w (k-j))) (date k n) := by
  have q := replaced p z w e k n g
  constructor
  · intro i l
    rw [replay,show duration (j+i)=duration j+duration i by unfold duration;omega,later,
      show location k n (j+i)=location k n j-75*↑i by unfold location;omega]
    exact (q.follow l).visible
  have u : location k n j=source (duration k) n+23+75*↑(k-j:Nat) := by
    unfold location start base;omega
  rw [u] at q
  have v := (joined (finalStation p z e k n).1 q.finish g).answers
  rw [show tick (duration k) n=date k n by unfold duration tick date;omega,←u] at v
  exact v

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor
