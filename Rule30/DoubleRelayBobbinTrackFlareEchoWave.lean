import Rule30.DoubleRelayBobbinTrackFlareEcho

/-! The same wave that caused the first 0011 keeps crossing farther
western copies of the alarm. Each crossing forces another failure
of the clock at the original seven sites. No new launch is needed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.FlareEcho
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word)
set_option Elab.async false

def west (x : Row) (k : Nat) : Row := fun i => x (i-13*↑k)

variable {x : Row} {n t k : Nat}

private theorem farther (h : Wave x (site n) t) (k : Nat) :
    Wave (west x k) (site (n+k)) t := by
  constructor
  · intro i l
    rw [west,h.1 _ (by unfold center site at *;omega)]
    congr 1
    unfold center site;omega
  have r : word (west x k) (center (site (n+k)) t) 5=word x (center (site n) t) 5 := by
    apply Center.words_equal
    intro i b
    rw [west]
    congr 1
    unfold center site;omega
  rw [r]
  exact h.2

/-- The k-th new crossing lies exactly 13k sites to the west and
26k ticks after the first alarm. -/
theorem crossing (h : Armed x (site n)) (f : first x t) (k : Nat) :
    lit (west (run x (t+26*k)) k) := by
  obtain ⟨j,e,rfl⟩ := (h.exact t).mp f
  have s := (h.start e).run (flightTime (n+k))
  rw [Nat.zero_add,←run_add,show 11*j+flightTime (n+k)=11*j+flightTime n+26*k by
    unfold flightTime;omega] at s
  exact (farther s k).arrives

theorem returnBound (f : lit (west x k)) : ∃u≤13*k,alarm (run x u) := by
  apply Classical.byContradiction
  intro b
  have g : ∀u≤13*k,clear (run x u) := by
    intro u l
    exact Classical.byContradiction (fun a => b ⟨u,l,a⟩)
  obtain ⟨p,l,r⟩ := reading (x:=x) (g 0 (by omega))
  apply broken f
  apply matched (p:=p-13*↑k) _ (by omega)
  intro i a c
  rw [west,extendsWest r l g _ (by omega) (by omega),show p-13*↑k+i=p+(i-13*↑k) by omega]

/-- A new report is guaranteed in every indicated interval. -/
theorem echo (h : Armed x (site n)) (f : first x t) (k : Nat) :
    ∃u,t+26*k≤u ∧ u≤t+39*k ∧ alarm (run x u) := by
  obtain ⟨s,l,v⟩ := returnBound (crossing h f k)
  rw [←run_add] at v
  exact ⟨t+26*k+s,by omega,by omega,v⟩

/-- In terms of time elapsed since the first report, the wait
to the next report is at most half that time plus 38 ticks. -/
theorem gap (h : Armed x (site n)) (f : first x t) (s : Nat) :
    ∃u,t+s≤u ∧ u≤t+s+s/2+38 ∧ alarm (run x u) := by
  obtain ⟨u,l,g,v⟩ := echo h f ((s+25)/26)
  exact ⟨u,by omega,by omega,v⟩

private theorem warm (h : Armed x (site n)) (t : Nat)
    (e : ∀j≤t/11,¬release x (site n) j) : clear (run x t) := by
  have g := ((h.hold e).prefix (t%11) (by omega)).1
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at g
  apply matched (p:=47+39*↑(t%11)-site n) _ (by unfold site;omega)
  intro i a b
  rw [g _ (by unfold site;omega)]
  congr 1;omega

/-- Only the final two rows before the first hit reach the eastern
boundary of the seven sites. Both still have the correct stock bit. -/
private theorem approach (h : Wave x (site n) t) (b : t<flightTime n) : clear x := by
  have g := h.1
  have u : 1≤center (site n) t := by unfold center site; unfold flightTime at b;omega
  apply matched (p:=phase t-center (site n) t) _ (by unfold phase center site;omega)
  intro i a e
  by_cases d : i<center (site n) t
  · rw [g _ d]
    congr 1;omega
  have z : center (site n) t=1 := by omega
  rw [show i=1 by omega,z,Int.sub_add_cancel]
  have f := h.2
  rw [z] at f
  have m : ∀j : Fin 32, (flight 16).testBit j.val=true ∨ (flight 17).testBit j.val=true →
      j.val.testBit 0=false := by decide +kernel
  have l : t%26=16 ∨ t%26=17 := by unfold center site at z;omega
  have w := m ⟨word x 1 5,Center.Reverse.short ..⟩ (by
    rcases l with v|v <;> rw [v] at f
    · exact Or.inl f
    exact Or.inr f)
  rw [Center.word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero] at w
  rw [w,same (modulo t)]
  rcases l with v|v <;> rw [v] <;> decide

theorem before (h : Armed x (site n)) (f : first x t) {u : Nat} (l : u<t) :
    clear (run x u) := by
  obtain ⟨j,e,rfl⟩ := (h.exact t).mp f
  by_cases b : u<11*j
  · exact warm h u (fun k v => e.2 _ (by omega))
  have g := (h.start e).run (u-11*j)
  rw [Nat.zero_add,←run_add,Nat.add_sub_of_le (by omega)] at g
  exact approach g (by omega)

def recurring (x : Row) := ∀cut,∃u≥cut,alarm (run x u)

/-- The first alarm, if any, occurs exactly at the original 0011.
On the other branch the seven-site detector stays quiet forever. -/
theorem result (h : Armed x (site n)) :
    (∀t,first x t ↔ alarm (run x t) ∧ ∀u<t,clear (run x u)) ∧
    ((∃t,alarm (run x t)) ↔ rings x) ∧ (recurring x ↔ rings x) := by
  have seen : (∃t,alarm (run x t)) ↔ rings x := by
    constructor
    · rintro ⟨t,v⟩
      apply h.detector.mpr
      exact Classical.byContradiction fun s => v (warm h t (fun j _ e => s ⟨j,e⟩))
    rintro ⟨t,v⟩
    exact ⟨t,broken v⟩
  refine ⟨?_,seen,?_⟩
  · intro t
    constructor
    · exact fun f => ⟨broken f.1,fun _ u => before h f u⟩
    rintro ⟨v,d⟩
    obtain ⟨j,e⟩ := earliest (h.detector.mp (seen.mp ⟨t,v⟩))
    have f := h.report e
    have r : t=11*j+flightTime n := by
      rcases Nat.lt_trichotomy t (11*j+flightTime n) with l|l|l
      · exact False.elim (v (before h f l))
      · exact l
      exact False.elim (broken f.1 (d _ l))
    rwa [r]
  constructor
  · intro p
    obtain ⟨j,_,v⟩ := p 0
    exact seen.mp ⟨j,v⟩
  intro r cut
  obtain ⟨j,e⟩ := earliest (h.detector.mp r)
  obtain ⟨u,l,_,g⟩ := echo h (h.report e) cut
  exact ⟨u,by omega,g⟩

theorem triggered (h : Armed x (site n)) :
    recurring x ↔ ∃k,low x (site n) k := (result h).2.2.trans h.heard

end Rule30.DoubleRelay.Bobbin.Track.FlareEcho
