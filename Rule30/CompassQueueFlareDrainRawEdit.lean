import Rule30.CompassQueueFlareDrainRaw

/-!
The initial-cell change and the much later generated-head change
have the same effect on the clock through its first missing high.
The opposite change on the halting row keeps the clock intact forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drain.Raw
open Cut.Double (testAt)
open Column
set_option Elab.async false

def edit (d i k : Nat) := Copy.flip (run (board d i) (testAt k)) (pin d)
def sample (d i k t : Nat) :=
  if t<testAt k then run (board d i) t 2 else run (edit d i k) (t-testAt k) 2
def pulse (d k : Nat) := testAt k+15+26*distance d

variable {d i k t : Nat}

theorem only (d i k : Nat) (j : Int) :
    edit d i k j≠run (board d i) (testAt k) j ↔ j=pin d := by
  rw [edit,Copy.flip]
  split <;> simp_all

theorem cut (d i k : Nat) :
    edit d i k=east (distance d) (Cut.cut
      (run (Cut.Double.install.row (data d i)) (Cut.Double.time (3*k+1))) false) := by
  rw [edit,encoded,translated,←Cut.Double.trialTime k,run_add]
  funext j
  simp only [Cut.cut,show Cut.lag false=2 by decide,show Cut.pin false=10 by decide,
    east,Copy.flip,pin,show j-13*↑(distance d)=10 ↔ j=10+13*↑(distance d) by omega]

theorem prior (d i k t : Nat) (l : t≤testAt k) :
    sample d i k t=run (board d i) t 2 := by
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · rw [sample,if_neg (by omega),Nat.sub_self,run,edit,Copy.flip,if_neg (by unfold pin;omega)]
  rw [sample,if_pos l]

theorem doubleTick (k : Nat) : Bell.Crest.Scan.Panel.tickAt (2*k)=testAt k := by
  unfold Bell.Crest.Scan.Panel.tickAt testAt;omega

theorem veto (h : i≤depth d) (t : Nat) :
    sample d i (slot (depth d) i) t=Heartbeat.high 0 t := by
  let k := slot (depth d) i
  have m := marked h
  have a := Cut.Double.signal (form d i) (k:=k) (fun j l => (m.1 _ l).2)
  have p := a.2.2 m.2
  change sample d i k t=_
  by_cases u : t<testAt k
  · rw [sample,if_pos u]
    have w := (Heartbeat.clock (armed ..) (packetWave h)).2.1
    rw [←lengthSync] at w
    exact (w t (by unfold k at u;omega)).trans (phase ..)
  rw [sample,if_neg u,cut,lockedAt (aligned d) p (2*k),doubleTick,Nat.add_sub_of_le (by omega)]

theorem forced (d k : Nat) : Wave (edit d (depth d+1) k) (site (distance d)) 2 := by
  have a := Cut.Double.signal (form d _) (beforeLive d (3*k+1))
  have e := beforeLive d (3*k+2) (3*k+1) (by omega)
  have b := a.1
  have u := (Bool.not_eq_false _).mp (mt a.2.1.mp e)
  rw [u] at b
  rw [cut]
  exact eastWave (Cut.forcedWave b false) _

theorem spectrum (d k : Nat) :
    (∀ t<pulse d k,sample d (depth d+1) k t=Heartbeat.high 0 t) ∧
    sample d (depth d+1) k (pulse d k-1)=false ∧
    sample d (depth d+1) k (pulse d k)=false ∧ Heartbeat.high 0 (pulse d k)=true := by
  have g := forced d k
  have p := Heartbeat.phase (distance d) (2+52*k)
  have e : 11*(2+52*k)+flightTime (distance d)-2=pulse d k-1 := by unfold flightTime pulse testAt;omega
  have f : 11*(2+52*k)+flightTime (distance d)-1=pulse d k := by unfold flightTime pulse testAt;omega
  rw [e,f,phase,phase] at p
  have a : sample d (depth d+1) k (pulse d k-1)=false := by
    rw [sample,if_neg (by unfold pulse;omega)]
    exact Column.contact (g.run _) (.inl (by unfold pulse flightTime;omega))
  refine ⟨?_,a,?_,p.2⟩
  · intro t l
    by_cases u : t<testAt k
    · rw [sample,if_pos u,intact]
    by_cases z : t=pulse d k-1
    · rw [z,a,p.1]
    rw [sample,if_neg u,incoming (g.run _) (by unfold pulse flightTime at *;omega),
      calendar (aligned d) (2*k),doubleTick,Nat.add_sub_of_le (by omega)]
  rw [sample,if_neg (by unfold pulse;omega)]
  exact Column.contact (g.run _) (.inr (by unfold pulse flightTime;omega))

/-- The same fixed negative installation answers the pin experiment
    after arbitrarily many generated zero readings. -/
theorem indefinite (d k : Nat) (l : 9*d+7≤3*k+1) :
    let w := data d (depth d+1)
    (writes w (3*k+1))[3*k+1-w.length]?=some false ∧
    run (board d (depth d+1)) (testAt k) (pin d)=true ∧
    (∀ t,run (board d (depth d+1)) t 2=Heartbeat.high 0 t) ∧
    (∀ t<pulse d k,sample d (depth d+1) k t=run (board d (depth d+1)) t 2) ∧
    sample d (depth d+1) k (pulse d k)=false ∧ run (board d (depth d+1)) (pulse d k) 2=true :=
  ⟨(recurring d k l).1,(recurring d k l).2.2,intact d,
    fun t b => ((spectrum d k).1 t b).trans (intact d t).symm,
    (spectrum d k).2.2.1,(intact d _).trans (spectrum d k).2.2.2⟩

/-- One bit at installation or one bit on the generated return.
    These are separate experiments on copies of the live row. -/
theorem causal (h : i≤depth d) :
    let live := board d (depth d+1)
    let hit := board d i
    let k := slot (depth d) i
    let T := stamp (finish (depth d) i)
    hit=Copy.flip live (cell d i) ∧
    run live (testAt k) (pin d)=true ∧ run hit (testAt k) (pin d)=false ∧
    (∀ t≤T,sample d (depth d+1) k t=run hit t 2) ∧
    (∀ t,sample d i k t=run live t 2) ∧
    Heartbeat.breaks hit T ∧ Exhaust (data d i) (finish (depth d) i) := by
  have s := spectrum d (slot (depth d) i)
  rw [pulse,lengthSync] at s
  have g := Heartbeat.clock (armed ..) (packetWave h)
  have l : 9*d+7≤3*slot (depth d) i+1 := by unfold slot depth;omega
  refine ⟨single h,(recurring d _ l).2.2,(generated h).2.2,?_,
    fun t => (veto h t).trans (intact d t).symm,missed h,exhaustion h⟩
  intro t ht
  rcases Nat.eq_or_lt_of_le ht with rfl|u
  · exact s.2.2.1.trans g.2.2.2.symm
  exact (s.1 _ u).trans ((g.2.1 t u).trans (phase d t)).symm

theorem exampleCoordinates :
    (pin 0,cell 0 0,cell 0 1)=(868,1738,2024) ∧
    (testAt 3,testAt 4,stamp 19,stamp 22)=(1740,2312,3471,4043) := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drain.Raw
