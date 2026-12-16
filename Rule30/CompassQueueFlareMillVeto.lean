import Rule30.CompassQueueFlareMillDelay

/-!
A single change to the presence bit in transit can suppress the
report permanently. A separate intervention changes the last bit
of the station's first 000. Both preserve every downstream clock.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill
set_option Elab.async false

/-- True selects the presence bit, false the subsequent triple. -/
def cutTime (j : Nat) (b : Bool) := if b then 572*j else pinAt j
def cutSite (p : Nat) (b : Bool) := if b then point p else pin p
def shiftAt (p : Nat) (b : Bool) : Int := if b then delta p else 286*↑p
def cancel (n i r j : Nat) (b : Bool) :=
  Copy.flip (run (trigger n i r) (cutTime j b)) (cutSite (last n i-j) b)
def muted (n i r j : Nat) (b : Bool) (p : Nat) :=
  splice (seen n i r (clock p)) (trace (cancel n i r j b) (clock p)) (572*r+cutTime j b)

variable {n i j k r p t : Nat} {x : Row} {b : Bool}

theorem only (n i r j : Nat) (b : Bool) (a : Int) :
    cancel n i r j b a≠run (trigger n i r) (cutTime j b) a ↔ a=cutSite (last n i-j) b := by
  rw [cancel,Copy.flip];split <;> simp_all

private theorem translated (h : i≤n) (l : j≤last n i) (r : Nat) (u : b=true → 0<j) :
    ∃ y, Cut.PulseAt y 9 b ∧ slide (cancel n i r j b) (shiftAt (last n i-j) b)=Cut.cut y b := by
  cases b with
  | true =>
    refine ⟨_,pulse r h (u rfl) l,?_⟩
    rw [Cut.cut,show Cut.lag true=4 by decide,show Cut.pin true=8 by decide,shifted _ _ (u rfl)]
    funext a
    simp only [cancel,slide,Copy.flip,shiftAt,cutTime,cutSite,if_true,
      show a+delta (last n i-j)=point (last n i-j) ↔ a=8 by unfold delta point base;omega]
  | false =>
    have s : Station (trigger n i r) (last n i) := ready r h
    have q := s.down (p:=last n i-j) (by omega)
    rw [Nat.sub_sub_self l] at q
    refine ⟨_,q.signal,?_⟩
    rw [Cut.cut,show Cut.lag false=2 by decide,show Cut.pin false=10 by decide,←run_add,
      show rise j+2=pinAt j by unfold rise pinAt;omega,localRow,slideRun]
    funext a
    simp only [cancel,slide,Copy.flip,shiftAt,cutTime,cutSite,Bool.false_eq_true,if_false,
      show a+286*↑(last n i-j:Nat)=pin (last n i-j) ↔ a=10 by unfold pin;omega]

private theorem held (s : Cut.PulseAt x 9 b) (t : Nat) {a : Int} (u : a≤2) :
    run (Cut.cut x b) t a=bit (38+a+39*(↑(Cut.lag b)+↑t)) := by
  have g := Cut.sizes b
  by_cases l : t<Cut.delay b
  · rw [Cut.baseRun (Cut.west (Cut.contact s) b) t _ (by
      unfold Cut.total at g;unfold Cut.pin;omega)]
    exact same (by unfold Cut.pin;omega)
  have v := (Cut.lock s).keep (by unfold Cut.phaseAt;omega) (t-Cut.delay b)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at v
  rw [v.1 _ (by omega)]
  unfold Cut.total at g
  exact same (by unfold Cut.phaseAt Cut.total;omega)

theorem locked (h : i≤n) (l : j≤last n i) (u : b=true → 0<j)
    (d : p≤last n i-j) (r t : Nat) :
    trace (cancel n i r j b) (clock p) t=Column.Heartbeat.high 0 (572*r+cutTime j b+t) := by
  obtain ⟨y,a,e⟩ := translated h l r u
  let z := shiftAt (last n i-j) b
  have s : clock p-z≤2 := by unfold clock z shiftAt delta;split <;> omega
  have w := held a t s
  rw [←e,slideRun,slide,show clock p-z+shiftAt (last n i-j) b=clock p by unfold z;omega] at w
  rw [trace,w,Column.Heartbeat.high,Column.idle]
  cases b <;> exact same (by
    simp only [clock,z,shiftAt,delta,cutTime,Cut.lag,pinAt,Column.offset,site,
      if_true,if_false,Bool.false_eq_true]
    omega)

theorem steady (r : Nat) (h : i≤n) (d : p≤last n i) (l : t<572*r+event (last n i-p)) :
    seen n i r (clock p) t=Column.Heartbeat.high 0 t := by
  rw [seen,splice]
  split
  · exact stableColumn n t (by unfold last at *;omega)
  have s : Station (trigger n i r) (last n i) := ready r h
  have y := s.down d
  have a := (Column.Heartbeat.clock y.armed y.alarm).2.1 (t-572*r) (by omega)
  change trace (localRow _ _) 2 _=_ at a
  rw [localTrace] at a
  refine a.trans ?_
  unfold Column.Heartbeat.high Column.idle
  exact same (by unfold Column.offset;omega)

theorem veto (h : i≤n) (l : j≤last n i) (u : b=true → 0<j)
    (d : p≤last n i-j) (r t : Nat) :
    muted n i r j b p t=trace (idle n) (clock p) t := by
  rw [stableColumn _ _ (by unfold last at *;omega),muted,splice]
  split
  · apply steady r h (by omega)
    unfold cutTime pinAt event at *
    split at * <;> omega
  rw [locked h l u d,Nat.add_sub_of_le (by omega)]

theorem quietAfter (h : i≤n) (l : j≤last n i) (u : b=true → 0<j)
    (d : p≤last n i-j) (r t : Nat) :
    ¬double (muted n i r j b p) t := by
  rw [show muted n i r j b p=trace (idle n) (clock p) from funext (veto h l u d r)]
  exact noPair _ _ (by unfold last at *;omega)

theorem causal (r : Nat) (h : i≤n) (l : k≤n+1) :
    let j := i+1+k
    let w := input n i
    let p := last n i-j
    let y := trigger n i r
    (state w (5*j)).tape=pending n k ∧
    (writes w (5*j)).drop (5*(i+1))=pair++copies k ∧
    dropPair n k (state w (5*j))=start (live n) ∧
    port n k=point p ∧
    run y (572*j) (port n k)=true ∧ cancel n i r j true (port n k)=false ∧
    First (triple (seen n i r (pin p))) (572*r+pinAt j) ∧
    cancel n i r j false (pin p)=true ∧
    First (double (seen n i r 2)) (stamp (5*r+finish n i)) ∧
    (∀ b q t,q≤p → muted n i r j b q t=trace (idle n) (clock q) t) := by
  let j := i+1+k
  let p := last n i-j
  have a : j≤last n i := by unfold j last;omega
  have d : p≤last n i := Nat.sub_le _ _
  have e : port n k=point p := by
    rw [port,show last n 0-(k+1)=p by unfold p j last;omega]
  have g := (passOutput r h l).1
  have v := (stations r h d).1
  rw [show last n i-p=j by unfold p;omega] at v
  have z := v.1.2.2.2
  rw [seen,splice,if_neg (by omega),Nat.add_sub_cancel_left] at z
  have f := packet h l
  exact ⟨f.1,f.2.2.1,f.2.2.2,e,g,by
      change Copy.flip (run _ (572*j)) (point p) (port n k)=false
      rw [Copy.flip,if_pos e,g];rfl,v,by
      change Copy.flip (run _ (pinAt j)) (pin p) (pin p)=true
      rw [Copy.flip,if_pos rfl,show run _ _ _=false from z];rfl,
    (witness r h).2.2,fun _ _ _ b => veto h a (by unfold j;omega) b r _⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill
