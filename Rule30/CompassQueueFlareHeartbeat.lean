import Rule30.CompassQueueFlareColumnPrograms

/-! A physical clock at site 2. Compare each bit with its own
value eleven ticks earlier. The first disagreement is always
a missing high, and the spatial alarm follows one tick later. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat

def high (n t : Nat) := idle (offset n t)

def intact (x : Row) := ∀ t, run x (t+11) 2=run x t 2

def lost (x : Row) (t : Nat) :=
  11≤t ∧ run x (t-11) 2=true ∧ run x t 2=false

def breaks (x : Row) (t : Nat) :=
  lost x t ∧ ∀ i,11≤i → i<t → run x i 2=run x (i-11) 2

variable {x : Row} {n t : Nat}

theorem cycle (n t : Nat) : high n (t+11)=high n t := by
  unfold high idle
  exact same (by unfold offset;omega)

theorem prior (n : Nat) (e : 11≤t) : high n t=high n (t-11) := by
  have a := cycle n (t-11)
  rwa [Nat.sub_add_cancel e] at a

theorem phase (n k : Nat) : high n (11*k+flightTime n-2)=false ∧
    high n (11*k+flightTime n-1)=true := by
  unfold high idle
  rw [same (j:=40+39*16) (by unfold offset site flightTime;omega),
      same (i:=offset n (11*k+flightTime n-1)+2) (j:=40+39*17)
        (by unfold offset site flightTime;omega)]
  decide

theorem clock (h : Armed x (site n)) (e : first x (t+1)) :
    11≤t ∧ (∀ i<t,run x i 2=high n i) ∧ high n t=true ∧ run x t 2=false := by
  obtain ⟨k,_,a⟩ := (h.exact _).mp e
  have u := phase n k
  have m : 11≤t := by unfold flightTime at a;omega
  rw [show 11*k+flightTime n-2=t-1 by omega,
    show 11*k+flightTime n-1=t by omega] at u
  have q : first x ((t-1)+2) := by rwa [show t-1+2=t+1 by omega]
  have c := (complete h q).1
  unfold pair at c
  rw [Nat.sub_add_cancel (by omega : 1≤t)] at c
  refine ⟨m,?_,u.2,c.2⟩
  intro i l
  rcases Nat.eq_or_lt_of_le (by omega : i≤t-1) with rfl|s
  · exact c.1.trans u.1.symm
  exact before h (fun _ _ => e.2 _ (by omega))

theorem missing (h : Armed x (site n)) (e : first x (t+1)) : breaks x t := by
  obtain ⟨m,r,a,b⟩ := clock h e
  refine ⟨⟨m,?_,b⟩,?_⟩
  · rw [r _ (by omega),←prior _ m,a]
  intro i u v
  rw [r _ v,r _ (by omega),prior _ u]

theorem forever (h : Armed x (site n)) (q : ¬rings x) (t : Nat) :
    run x t 2=high n t := before h (fun j _ w => q ⟨j,w⟩)

theorem incompatible (b : lost x t) (a : run x t 2=run x (t-11) 2) : False :=
  Bool.false_ne_true (b.2.2.symm.trans (a.trans b.2.1))

theorem exact_clock (h : Armed x (site n)) : intact x ↔ ¬rings x := by
  constructor
  · intro c q
    obtain ⟨k,p⟩ := earliest (h.detector.mp q)
    have b := h.report p
    obtain ⟨t,e⟩ : ∃ t,11*k+flightTime n=t+1 :=
      ⟨11*k+flightTime n-1,by unfold flightTime;omega⟩
    rw [e] at b
    have y := (missing h b).1
    apply incompatible y
    have a := c (t-11)
    rwa [Nat.sub_add_cancel y.1] at a
  intro q t
  rw [forever h q,forever h q,cycle]

theorem event (h : Armed x (site n)) : (∃ t,lost x t) ↔ rings x := by
  constructor
  · rintro ⟨t,b⟩
    apply Classical.byContradiction
    intro y
    have a := (exact_clock h).mpr y (t-11)
    rw [Nat.sub_add_cancel b.1] at a
    exact incompatible b a
  intro q
  obtain ⟨k,p⟩ := earliest (h.detector.mp q)
  have b := h.report p
  rw [show 11*k+flightTime n=11*k+flightTime n-1+1 by unfold flightTime;omega] at b
  exact ⟨_,(missing h b).1⟩

theorem first_miss (h : Armed x (site n)) : breaks x t ↔ first x (t+1) := by
  refine ⟨fun a => ?_,missing h⟩
  obtain ⟨k,p⟩ := earliest (h.detector.mp ((event h).mp ⟨t,a.1⟩))
  have b := h.report p
  obtain ⟨j,e⟩ : ∃ j,11*k+flightTime n=j+1 :=
    ⟨11*k+flightTime n-1,by unfold flightTime;omega⟩
  rw [e] at b
  have c := missing h b
  rcases Nat.lt_trichotomy t j with l|l|l
  · exact False.elim (incompatible a.1 (c.2 t a.1.1 l))
  · rwa [l]
  exact False.elim (incompatible c.1 (a.2 j c.1.1 l))

theorem pair_time (h : Armed x (site n)) :
    breaks x (t+1) ↔ initialPair x t := by
  rw [first_miss h,time h]

theorem local_test (h : Armed x (site n)) :
    (∃ t,lost x t) ↔ detects x := (event h).trans (equivalence h).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column.Heartbeat
