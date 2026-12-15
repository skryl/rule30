import Rule30.DoubleTapePentTag

/-!
Intervene on any re-emission of the singleton. Keep every site-2
sample before the edit. No commands or receiver bits change.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tag
open Rule30.Two.Feedback.Five.Watch
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

def time (k : Nat) := ticks (4*k+2)
def edit (r k : Nat) := Recurrent.toggle (run (board r 0) (time k)) (pin r)
def trace (r k : Nat) := Window.sample (board r 0) (time k) (pin r)

variable {k r : Nat}

theorem due (h : k≤r) : time k+6566≤age r := by unfold time age steps ticks;omega

theorem emitted (h : k≤r) :
    run (board r 0) (ticks (4*k+1)) (pin r)=false ∧
    run (board r 0) (time k) (pin r)=true ∧ edit r k (pin r)=false ∧
    (source 0 (4*k+2)).tape=[true] := by
  obtain ⟨p,q,_⟩ := written k (steps r) (target r) (by unfold steps;omega)
  have a : run (board r 0) (time k) (pin r)=true := by rw [board,moved,atPin];exact q
  refine ⟨?_,a,?_,(generated k).2.1⟩
  · rw [board,moved,atPin];exact p
  rw [edit,Recurrent.toggle,if_pos rfl,a];rfl

theorem located (r k : Nat) :
    edit r k=place r (Recurrent.toggle (run (base r 0) (time k)) (-2)) := by
  rw [edit,board,moved]
  funext j
  simp only [place,Recurrent.toggle,show j-(pin r+2)= -2 ↔ j=pin r by omega]

theorem consumed (h : k≤r) :
    let z := Recurrent.toggle (run (base r 0) (time k)) (-2)
    Mode z 0 ∧ word (phase (4*k+2)) (read z)=[false] ∧
    Stored 3 (4*k+3) (steps r-(4*k+3)) (target r) (run z 6566) := by
  have g := drain k (steps r-(4*k+3)) (target r)
  rw [show 4*k+2+(steps r-(4*k+3)+1)=steps r by unfold steps;omega] at g
  exact g

/-- Immediately after the next standard transfer the residual tape is empty.
    Every remaining transfer keeps it empty. -/
theorem emptyAfter (h : k≤r) {j : Nat} (l : 4*k+3≤j) (u : j≤steps r) :
    let z : Row := fun i => run (edit r k) (ticks j-time k) (i+(pin r+2))
    read z=3 ∧ word (phase j) (read z)=[] := by
  have g := (consumed h).2.2
  rw [show steps r-(4*k+3)=(j-(4*k+3))+(steps r-j) by omega] at g
  have m := (g.many (k:=j-(4*k+3)) (n:=steps r-j)).2
  rw [dead] at m
  rw [located,moved,show ticks j-time k=6566+ticks (j-(4*k+3)) by unfold time ticks;omega,run_add]
  simp only [place,Int.add_sub_cancel,m.readout]
  exact ⟨trivial,(empty ..).mpr rfl⟩

theorem contactEdit (h : k≤r) :
    Key.Open (run (edit r k) (age r-time k)) (Window.index (age r)) true ∧
    run (edit r k) (age r-time k) (pin r)=true := by
  have g := (consumed h).2.2
  obtain ⟨p,m⟩ := g.many (k:=steps r-(4*k+3)) (n:=0)
  rw [load] at p
  rw [dead] at m
  rw [located,moved,show age r-time k=6566+ticks (steps r-(4*k+3)) by
    unfold age time ticks steps;omega,run_add]
  exact receiver p m

theorem rightEdit (r k : Nat) : Window.Blank (edit r k) := by
  have g : Window.Blank (board r 0) := ⟨_,blankRight r 0⟩
  exact (g.run _).edit _

theorem history (h : k≤r) :
    Window.History (board r 0) (time k) (pin r) true (date r) := by
  have b := due h
  have p := Window.late (rightEdit r k) (Nat.sub_le _ _) (contactEdit h).1
  rw [show Window.pin (age r)=pin r by rfl,(contactEdit h).2] at p
  apply Window.splice (report r 0) (by unfold date Window.date;omega)
    (by have := Window.pinLarge (age r);unfold pin;omega)
  rw [show date r-time k=age r-time k+Window.lag (age r) by unfold date Window.date;omega]
  exact p

/-- The edited column preserves the entire earlier periodic history, including
    the comparison across the edit. The first changed sample is a missing high. -/
theorem intervention (h : k≤r) :
    (∀ t<date r+1, trace r k t=run (board r 0) t 2) ∧
    11≤date r+1 ∧ trace r k (date r+1-11)=true ∧
    run (board r 0) (date r+1) 2=true ∧ trace r k (date r+1)=false := by
  have b := due h
  have u := Window.beatLate (rightEdit r k) (Nat.sub_le _ _) (contactEdit h).1
  rw [show Window.pin (age r)=pin r by rfl,(contactEdit h).2,show age r-(age r-time k)=time k by omega,
    show age r-time k+Window.lag (age r)+1=date r+1-time k by unfold date Window.date;omega] at u
  have l := u.long
  have p (t : Nat) (v : t<date r+1) : trace r k t=run (board r 0) t 2 := by
    rw [trace,Window.sample]
    split
    · rfl
    rename_i a
    rw [quiet]
    exact (u.prior (t-time k) (by omega)).trans (by rw [Nat.add_sub_of_le (by omega)])
  have g := u.active rfl
  rw [Nat.add_sub_of_le (by omega : time k≤date r+1)] at g
  refine ⟨p,by omega,?_,by rw [quiet,g.1],?_⟩
  · rw [p _ (by omega),quiet,←Column.Heartbeat.prior _ (by omega),g.1]
  rw [trace,Window.sample,if_neg (by omega)]
  exact g.2

/-- The same physical intervention is available at arbitrarily late times
    along this family of command schedules. -/
theorem delayed (n : Nat) :
    ∃ r k, n<time k ∧ time k+6566≤age r ∧
      (∀ t,run (board r 0) t 2=Column.Heartbeat.high 0 t) ∧
      Window.History (board r 0) (time k) (pin r) true (date r) :=
  ⟨n,n,by unfold time ticks;omega,due (Nat.le_refl n),quiet n,history (Nat.le_refl n)⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tag
