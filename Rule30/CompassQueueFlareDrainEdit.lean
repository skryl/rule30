import Rule30.CompassQueueFlareDrainPin
import Rule30.CompassQueueFlareColumnEdit

/-!
Change only the sampled candidate, with no modification to the
earlier column history. The experiment also works at every trial
on a single nonterminating installation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drain
open Bell.Crest.Scan.Panel (tickAt)
open Bell.Crest.Scan.Relay (listen)
open Column
open Center.Reverse (word)
set_option Elab.async false

def edit (d i k : Nat) := Copy.flip (run (board d i) (tickAt k)) (pin d)

def sample (d i k t : Nat) :=
  if t<tickAt k then run (board d i) t 2 else run (edit d i k) (t-tickAt k) 2

def pulse (d k : Nat) := tickAt k+15+26*distance d

variable {x : Row} {d i k t : Nat}

theorem only (d i k : Nat) (j : Int) :
    edit d i k j≠run (board d i) (tickAt k) j ↔ j=pin d := by
  rw [edit,Copy.flip]
  split <;> simp_all

theorem cut (d i k : Nat) :
    edit d i k=east (distance d) (Cut.cut
      (run (Bell.Crest.Scan.Panel.code.row (data d i)) (listen k)) false) := by
  rw [edit,encoded,translated,Bell.Crest.Scan.Panel.atPin k,run_add]
  funext j
  simp only [Cut.cut,show Cut.lag false=2 by decide,show Cut.pin false=10 by decide,
    east,Copy.flip,pin,show j-13*↑(distance d)=10 ↔ j=10+13*↑(distance d) by omega]

theorem prior (d i k t : Nat) (l : t≤tickAt k) :
    sample d i k t=run (board d i) t 2 := by
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · rw [sample,if_neg (by omega),Nat.sub_self,run,edit,Copy.flip,if_neg (by unfold pin;omega)]
  rw [sample,if_pos l]

theorem calendar {n : Nat} (l : n%11=0) (k t : Nat) :
    idle (Column.offset n (2+t))=Heartbeat.high 0 (tickAt k+t) := by
  unfold Heartbeat.high idle
  exact same (by unfold Column.offset site tickAt;omega)

theorem lockedAt {n : Nat} (l : n%11=0) (h : Cut.PulseAt x 9 false) (k t : Nat) :
    run (east n (Cut.cut x false)) t 2=Heartbeat.high 0 (tickAt k+t) := by
  rw [translated,east,←calendar l k t]
  by_cases l : t<Cut.delay false
  · rw [Cut.baseRun (Cut.west (Cut.contact h) false) t _ (by
      rw [show Cut.delay false=7 by decide] at l
      rw [show Cut.pin false=10 by decide];omega),idle]
    exact same (by unfold Column.offset site Cut.pin Cut.lag;dsimp;omega)
  have g := (Cut.lock h).keep (by decide) (t-Cut.delay false)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at g
  rw [g.1 _ (by omega),idle]
  change ¬t<7 at l
  exact same (by unfold Column.offset site Cut.phaseAt Cut.total Cut.lag Cut.delay;dsimp;omega)

theorem locked (h : Cut.PulseAt x 9 false) (d k t : Nat) :
    run (east (distance d) (Cut.cut x false)) t 2=Heartbeat.high 0 (tickAt k+t) :=
  lockedAt (by unfold distance;omega) h k t

/-- Editing a generated one prevents every future break, on the
    same command tape and through the same period-143 exterior. -/
theorem veto (h : i≤depth d) (t : Nat) :
    sample d i (slot (depth d) i) t=Heartbeat.high 0 t := by
  let k := slot (depth d) i
  have m := marked h
  have a := Bell.Crest.Scan.Panel.signal (w:=data d i) (k:=k) (fun j l => (m.1 _ l).2)
  have p := a.2.2 m.2
  change sample d i k t=_
  by_cases u : t<tickAt k
  · rw [sample,if_pos u]
    have w := (Heartbeat.clock (armed ..) (packetWave h)).2.1
    rw [←lengthSync] at w
    exact (w t (by unfold k at u;omega)).trans (phase ..)
  rw [sample,if_neg u,cut,locked p d k,Nat.add_sub_of_le (by omega)]

theorem eastWave (h : Wave x (site 0) 2) (n : Nat) : Wave (east n x) (site n) 2 := by
  refine ⟨?_,?_⟩
  · intro j l
    rw [east,h.1 _ (by unfold center site at *;omega)]
    congr 1;unfold center site;omega
  have e : word (east n x) (center (site n) 2) 5=word x (center (site 0) 2) 5 := by
    simp only [word,east]
    congr 1 <;> simp only [show center (site n) 2-13*n=center (site 0) 2 by unfold center site;omega,
      show center (site n) 2+1-13*n=center (site 0) 2+1 by unfold center site;omega,
      show center (site n) 2+1+1-13*n=center (site 0) 2+1+1 by unfold center site;omega,
      show center (site n) 2+1+1+1-13*n=center (site 0) 2+1+1+1 by unfold center site;omega,
      show center (site n) 2+1+1+1+1-13*n=center (site 0) 2+1+1+1+1 by unfold center site;omega]
  rw [e]
  exact h.2

theorem forced (d k : Nat) : Wave (edit d (depth d+1) k) (site (distance d)) 2 := by
  have a := Bell.Crest.Scan.Panel.signal (beforeLive d (3*k+1))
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
  have p := Heartbeat.phase (distance d) (2+26*k)
  have e : 11*(2+26*k)+flightTime (distance d)-2=pulse d k-1 := by unfold flightTime pulse tickAt;omega
  have f : 11*(2+26*k)+flightTime (distance d)-1=pulse d k := by unfold flightTime pulse tickAt;omega
  rw [e,f,phase,phase] at p
  have a : sample d (depth d+1) k (pulse d k-1)=false := by
    rw [sample,if_neg (by unfold pulse;omega)]
    exact Column.contact (g.run _) (.inl (by unfold pulse flightTime;omega))
  refine ⟨?_,a,?_,p.2⟩
  · intro t l
    by_cases u : t<tickAt k
    · rw [sample,if_pos u,intact]
    by_cases z : t=pulse d k-1
    · rw [z,a,p.1]
    rw [sample,if_neg u,incoming (g.run _) (by unfold pulse flightTime at *;omega),
      calendar (n:=distance d) (by unfold distance;omega) k,Nat.add_sub_of_le (by omega)]
  rw [sample,if_neg (by unfold pulse;omega)]
  exact Column.contact (g.run _) (.inr (by unfold pulse flightTime;omega))

theorem firstPair (d k : Nat) :
    let c := sample d (depth d+1) k
    c (pulse d k-1)=false ∧ c (pulse d k)=false ∧
    ∀ t<pulse d k-1, ¬(c t=false ∧ c (t+1)=false) := by
  have p := spectrum d k
  refine ⟨p.2.1,p.2.2.1,?_⟩
  intro t l h
  have a := h.1
  have b := h.2
  rw [p.1 _ (by omega),←intact d] at a
  rw [p.1 _ (by omega),←intact d] at b
  exact silent d ((equivalence (armed ..)).mp ⟨t,a,b⟩)

/-- On one fixed row each late zero really is a generated symbol.
    Replacing any one of them launches a break after a common delay. -/
theorem indefinite (d k : Nat) (l : 9*d+7≤3*k+1) :
    let w := data d (depth d+1)
    (writes w (3*k+1))[3*k+1-w.length]?=some false ∧
    run (board d (depth d+1)) (tickAt k) (pin d)=true ∧
    (∀ t,run (board d (depth d+1)) t 2=Heartbeat.high 0 t) ∧
    (∀ t<pulse d k,sample d (depth d+1) k t=run (board d (depth d+1)) t 2) ∧
    sample d (depth d+1) k (pulse d k)=false ∧ run (board d (depth d+1)) (pulse d k) 2=true :=
  ⟨(recurring d k l).1,(high d k).2,intact d,
    fun t b => ((spectrum d k).1 t b).trans (intact d t).symm,
    (spectrum d k).2.2.1,(intact d _).trans (spectrum d k).2.2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drain
