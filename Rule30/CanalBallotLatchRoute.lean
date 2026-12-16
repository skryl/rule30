import Rule30.CanalBallotLatchSeed

/-! The clock resumes or remains blocked. Every full retained
sample is a causal cut of the positive signal. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Latch
open Screen (Seen)
open Meter.Thirteen (FirstAt)
set_option Elab.async false

variable {x y : Row} {s b : Int} {a v e : Bool} {k n i t : Nat}

theorem Seed.deny (h : Seed x b a v) (r : result a v e=false) (k i : Nat) :
    ¬hit (path x (b-41) e i) (b-41-41*↑k) := by
  by_cases l : i<223
  · rw [path,if_pos l];exact h.before.1.dark k i l
  rw [path,if_neg l]
  exact ((h.ready e).blocked r).1 k _

theorem Seed.blocked (h : Seed x b a v) (r : result a v e=false) (i : Nat) :
    path x (b-41) e (232+13*i) (b-41+6)=false := by
  rw [show 232=223+9 by decide,Nat.add_assoc,after223]
  exact ((h.ready e).blocked r).2 i

theorem Seed.emit (h : Seed x b a v) (r : result a v e=true) :
    trace (frontRow x (b-41) e) (b-41) 235 (delay e) ∧
    Pulse (run (frontRow x (b-41) e) (delay e)) (b-41) :=
  (h.second e).emit ((incoming a v e).2 r) (by cases e <;> decide)

theorem Seed.deliver (h : Seed x b a v) (r : result a v e=true) (k : Nat) :
    let y := path x (b-41) e
    FirstAt (fun i => hit (y i) (b-41-41*↑k)) (due e+129*k) ∧
    Pulse (y (due e+129*k)) (b-41-41*↑k) := by
  obtain ⟨g,w⟩ := h.emit r
  obtain ⟨⟨j,m⟩,p⟩ := Canal.deliver g w k
  dsimp only [FirstAt,due]
  rw [Nat.add_assoc,after223]
  refine ⟨⟨j,?_⟩,p⟩
  intro i l
  by_cases t : i<223
  · rw [path,if_pos t];exact h.before.1.dark k i t
  rw [path,if_neg t]
  exact m _ (by omega)

theorem Seed.still (h : Seed x b true v) (i : Nat) (l : i<6) (a : v=false ∨ i<4) :
    Seen (path x (b-41) v (232+13*i)) (b-41) 10 12
      (if v=false ∧ i=1 then 0x574 else 0x974) := by
  have t := activeLaps v ⟨i,l⟩ a
  have d : Gate.toward (delay v) 235 (Latch.contact true v v)
      (Gate.advance (delay v) 235 (Latch.contact true v v))=true :=
    by cases v <;> decide +kernel
  have u := ((h.second v).play
    (initialPart (k:=9+13*i) d (by cases v <;> unfold delay <;> simp <;> omega)) (by omega)).2
  have j := Junction.low u (by omega) t
  rw [show 232=223+9 by decide,Nat.add_assoc,after223]
  exact ⟨j.1.phase (by omega),j.2⟩

def cut (x : Row) (s : Int) (i : Nat) := Repair.intervene x (lap i) (s+6)

theorem Seed.planted (h : Seed x b true false) (l : i<10) :
    ∃u : Bool, Seen (run x (lap i)) (b-41) 10 12 (if u then 0x574 else 0x974) := by
  by_cases g : i<4
  · have y := (h.held false g).2 rfl
    rw [genuine] at y
    exact ⟨decide (i%2=1),by simpa only [decide_eq_true_eq,present] using y⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g)
  have y := h.still j (by omega) (.inl rfl)
  rw [genuine,←show lap (4+j)=232+13*j by unfold lap;omega] at y
  exact ⟨decide (j=1),by simpa using y⟩

theorem Seed.cut (h : Seed x b true false) (l : i<10) :
    run x (lap i) (b-41+6)=true ∧
    (∀k : Nat,Latch.cut x (b-41) i (lap i+13*k) (b-41+6)=false) ∧
    ∀k t : Nat,¬hit (Latch.cut x (b-41) i t) (b-41-41*↑k) := by
  obtain ⟨u,y⟩ := h.planted l
  obtain ⟨m,w,g⟩ := erase y
  refine ⟨m,?_,?_⟩
  · intro k
    rw [Latch.cut,Repair.intervene,if_neg (by omega),Nat.add_sub_cancel_left]
    exact g k
  intro k t
  rw [Latch.cut,Repair.intervene]
  split
  · rename_i f
    have z := h.deliver (e:=false) (by decide) k
    rw [genuine] at z
    exact z.1.2 t (by change t<337+129*k;unfold lap at f;omega)
  exact w k _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Latch
