import Rule30.CanalBallotReleaseTag

/-! Toggle only the occupancy at command 19, on all six words
whose generated head is zero. One case uses an alternative packet
that regenerates the canonical packet one station to the west. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Release.Slot
open Pending (Seed)
open Screen (Seen Clear)
open Meter.Thirteen (FirstAt)
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8100

def altered (p q c : Bool) := Gate.alter (secondSlot p q c false) 29 true
def packet (p q : Bool) : Nat := if !p && !q then 0x9adb else 0xadb
def start (x : Row) (b : Int) := Gate.switch (run x 56) (b-11) true
def path (x : Row) (b : Int) := Repair.intervene x 56 (b-11)

variable {x : Row} {b : Int} {p q c : Bool} {k i t : Nat}

theorem crossing (p q : Bool) : Screen.check 16 (· == 0xadb) 129 12
    (Repair.band 57 (0xb43a3761b3+(packet p q <<< 41)))=true := by
  unfold packet
  split <;> decide +kernel

theorem normalize (h : Seen x b 11 16 (packet p q)) :
    Clear (run x) 0 129 (b-41) ∧ Pulse (run x 129) (b-41) := by
  have g : Seen x (b-41) 12 57 (0xb43a3761b3+(packet p q <<< 41)) := by
    have r := Train.slide (r:=12) (w:=0xb43a3761b3) h (by decide +kernel) (by decide)
    cases p <;> cases q <;> exact r
  obtain ⟨f,j⟩ := Repair.project g (by decide) (crossing p q)
  exact ⟨f,j.1.phase (by decide),j.2⟩

private theorem facts : ∀p q : Bool,Pending.bit p q=true →
    let z := altered p q true
    let w := Gate.advance 73 68 z
    Gate.toward 73 68 z w=true ∧ w%2^16=packet p q ∧
      inspect sleeps 504 68 (altered p q false)=true := by decide +kernel

theorem later (x : Row) (b : Int) (l : 56≤t) (i : Nat) :
    path x b (t+i)=run (path x b t) i := by
  rw [path,Repair.intervene,if_neg (by omega),Repair.intervene,if_neg (by omega),
      ←run_add,show t+i-56=t-56+i by omega]

theorem after56 (x : Row) (b : Int) (i : Nat) :
    path x b (56+i)=run (start x b) i := by
  rw [path,Repair.intervene,if_neg (by omega),Nat.add_sub_cancel_left]
  rfl

theorem initial (h : Seed x b p q c) :
    Gate.Match (start x b) (b-41) 515 68 (altered p q c) := by
  have z := aligned h false
  rw [Pending.branch,Gate.ordinary,←run_add,show 53+3=56 by decide] at z
  have y := z.edited 29 true
  rw [show b-41+1+↑(29:Nat)=b-11 by omega] at y
  exact y

theorem before (h : Seed x b p q c) (k : Nat) (l : i<56) :
    ¬hit (path x b i) (b-41-41*↑k) := by
  have z := h.early false false k (i:=i) (by omega)
  rw [Pending.genuine] at z
  rw [path,Repair.intervene,if_pos l]
  exact z

theorem launch (h : Seed x b p q true) (g : Pending.bit p q=true) :
    Clear (path x b) 0 129 (b-41) ∧ Seen (path x b 129) (b-41) 11 16 (packet p q) := by
  obtain ⟨f,z⟩ := (initial h).play (facts p q g).1 (by decide)
  have w := Junction.low z (k:=16) (by decide) (facts p q g).2.1
  rw [show 129=56+73 by decide,after56]
  refine ⟨?_,w.1.phase (by decide),w.2⟩
  intro j l k
  rw [Nat.zero_add]
  by_cases t : j<56
  · exact before h k t
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt t)
  rw [after56]
  exact f.dark k _ (by omega)

theorem deliver (h : Seed x b p q true) (g : Pending.bit p q=true) (k : Nat) :
    FirstAt (fun t => hit (path x b t) (b-82-41*↑k)) (258+129*k) ∧
    Pulse (path x b (258+129*k)) (b-82-41*↑k) := by
  obtain ⟨l,z⟩ := launch h g
  obtain ⟨j,r⟩ := normalize z
  rw [←later _ _ (by decide),show 129+129=258 by decide,show b-41-41=b-82 by omega] at r
  obtain ⟨⟨m,w⟩,y⟩ := r.arrival k
  dsimp only [FirstAt]
  rw [later _ _ (by decide)]
  refine ⟨⟨m,?_⟩,y⟩
  intro i t
  by_cases d : i<129
  · have a := l i d (k+1)
    rwa [Nat.zero_add,show b-41-41*↑(k+1:Nat)=b-82-41*↑k by omega] at a
  by_cases e : i<258
  · obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt d)
    have a := j f (by omega) k
    rw [Nat.zero_add,show b-41-41=b-82 by omega] at a
    rw [later _ _ (by decide)]
    exact a
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  rw [later _ _ (by decide)]
  exact w _ (by omega)

theorem deny (h : Seed x b p q false) (g : Pending.bit p q=true) (k i : Nat) :
    ¬hit (path x b i) (b-41-41*↑k) := by
  by_cases d : i<56
  · exact before h k d
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt d)
  rw [after56]
  obtain ⟨t,z⟩ := (initial h).lock (facts p q g).2.2 (by decide)
  exact t.off z.forever k j

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Release.Slot
