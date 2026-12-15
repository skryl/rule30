import Rule30.TwoSixValveTrackFleet

/-!
Schedule the command and the first pair of operands at the same
tap indices. During a digit sweep their indices increase by three
per request. The final write moves them to the next instruction.
The alarm index also increases across instructions.
-/
namespace Rule30.Two.Six.Valve.Track.Fleet
open Ray.Field (Board Calibrated)
open Log (address)

def Scheduled (s : Board) (u : Port) (base tag : Nat) :=
  ∃ xs, Journey s u (u.width+3) base tag xs

variable {s : Board} {u v : Port} {base tag c e i lag m d j k o x : Nat}
variable {w : List Bool} {ds : List Nat} {a : Log.Entry m} {mode : Mode}
variable {p : Ray.Table m} {A B : Machine m} {state : Ray.State m}

theorem loads (h : Load s w i u) : ∃ xs, Journey s u u.width 0 0 xs := by
  induction h with
  | start => exact ⟨_,.start _⟩
  | more _ y ih =>
    obtain ⟨_,z⟩ := ih
    obtain ⟨xs,x⟩ := z.advance y (by decide) (Nat.le_add_right _ _) (Nat.le_refl _) (Nat.le_refl _)
    obtain ⟨_,_,_,_,rfl⟩ := y
    exact ⟨_,x⟩

theorem primed (g : Prime s w a A) :
    Scheduled s A.port (address (Ray.ROM.length m) A.first)
      (address (Ray.ROM.length m) (A.first-(m+2))) := by
  obtain ⟨u,v,k,y,rfl⟩ := g
  obtain ⟨_,z⟩ := loads k
  obtain ⟨xs,t⟩ := z.advance y (by decide) (Nat.le_add_right _ _)
    (Nat.zero_le (address (Ray.ROM.length m) (a.1.val+1)))
    (Nat.zero_le (address (Ray.ROM.length m) (a.1.val+1-(m+2))))
  obtain ⟨_,_,_,_,rfl⟩ := y
  exact ⟨_,t⟩

theorem Scheduled.write (q : Scheduled s u base tag) (y : Write s u lag d v)
    (l : base≤c) (b : tag≤e) : Scheduled s v c e := by
  obtain ⟨_,z⟩ := q
  obtain ⟨_,t⟩ := z.advance y (by decide) (by omega) l b
  obtain ⟨_,_,_,_,rfl⟩ := y
  exact ⟨_,t⟩

theorem Scheduled.pass (q : Scheduled s u base tag) (g : Pass s u ds v) :
    Scheduled s v base tag := by
  induction g with
  | nil => exact q
  | cons e _ ih => exact ih (q.write e (Nat.le_refl _) (Nat.le_refl _))

theorem Scheduled.early (q : Scheduled s u base tag) (g : Pass s u ds v)
    (l : 0<ds.length) (x : tag≤e) : Scheduled s v base e := by
  cases g with
  | nil => cases l
  | cons a b => exact (q.write a (Nat.le_refl _) x).pass b

theorem Scheduled.flow (q : Scheduled s u (address o j) tag) (g : Flow s o mode u x j k v)
    (l : address o (j+k)≤c) (b : tag≤e) : Scheduled s v c e := by
  induction g with
  | last y => exact q.write y l b
  | more _ t _ ih =>
    apply ih (q.write t (by unfold address;omega) (Nat.le_refl _))
    unfold address at *
    omega

def Arranged (s : Board) (u : Machine m) :=
  Scheduled s u.port (address (Ray.ROM.length m) u.first)
    (address (Ray.ROM.length m) (u.first-(m+2)))

theorem Arranged.dispatch (q : Arranged s A) (g : Dispatch s p A B) : Arranged s B := by
  obtain ⟨_,_,_,_,y,t,rfl⟩ := g
  unfold Arranged at q ⊢
  have l := q.early (e:=address (Ray.ROM.length m) (A.first+A.digits+1)) y
    (by rw [Grid.size];omega) (by unfold address;omega)
  exact l.flow t (by simp only [address];omega) (by simp only [address];omega)

theorem schedule (g : Run s w p a i A) : Arranged s A := by
  induction g with
  | initial y => exact primed y
  | more _ t ih => exact ih.dispatch t

theorem feasible (h : Calibrated s) (g : Run s w p a i A) :
    ∃ xs paths, Journey s A.port (A.port.width+3)
      (address (Ray.ROM.length m) A.first) (address (Ray.ROM.length m) (A.first-(m+2))) xs ∧
      Covers s paths xs ∧ ∀ j, Mux.Walk.UnitSpeed (paths j) := by
  obtain ⟨xs,x⟩ := schedule g
  obtain ⟨paths,e,b⟩ := x.realized h
  exact ⟨xs,paths,x,e,fun j => (b j).1⟩

end Rule30.Two.Six.Valve.Track.Fleet
