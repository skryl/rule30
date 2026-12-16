import Rule30.TagRelayApexLampBoot

/-! Exact start and completion times. An ordinary source cannot be
made to set the sensor even by forging all four delivered bits.
Under erasures, a halt is heard at each successful retransmission. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp.Live
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Serial (Edits)
set_option Elab.async false

def delay (dense : Bool) : Nat := if dense then 146968 else 146963
def ended (r : Nat → Row) (dense : Bool) (t : Nat) :=
  ∃u,t=u+delay dense ∧ test r dense u

theorem last (dense : Bool) :
    let required := fun j : Nat => j<146969 ∧
      (dense=true ∨ j≤6 ∨ ∃k,k<372 ∧ j=Beacon.Long.probe k)
    required (delay dense) ∧ ∀j,required j → j≤delay dense := by
  dsimp only
  have a : Beacon.Long.probe 371=146963 := by decide +kernel
  cases dense with
  | true =>
    refine ⟨⟨by decide,Or.inl rfl⟩,?_⟩
    intro j p
    change j≤146968
    omega
  | false =>
    refine ⟨⟨by decide,Or.inr (Or.inr ⟨371,by decide,a.symm⟩)⟩,?_⟩
    rintro j ⟨_,c|d|⟨k,l,rfl⟩⟩
    · contradiction
    · exact Nat.le_trans d (by decide)
    change Beacon.Long.probe k≤146963
    have := Beacon.Long.high k
    by_cases p : k=371
    · rw [p,a];omega
    omega

variable {x : Row} {i : Nibble} {e : Edits}

theorem auth (g : Ready x west i) (e : Edits) (dense : Bool) (t : Nat) :
    test (runWith x e) dense t ↔ Retry.Live.Halts i ∧ (e 0).getD true=true ∧
      ∃k,t=showAt k ∧ Retry.block (Retry.delivered (source x) e) (k+1)=Retry.flag := by
  rw [reports g,←Retry.Live.correct]
  cases a : Retry.Live.result i <;> simp [Retry.fired]
  cases (e 0).getD true <;> simp

theorem reject (g : Ready x west i) (l : ¬Retry.Live.Halts i) (e : Edits) (dense : Bool) (t : Nat) :
    ¬test (runWith x e) dense t := fun u => l ((auth g e _ _).mp u).1

theorem train_at (g : Ready x west i) (e : Edits) (k : Nat) :
    Retry.block (Retry.sent (source x) e) (k+1)=Retry.flag ↔
      Retry.Live.Halts i ∧ (e 0).getD true=true := by
  rw [train (connected g),←Retry.Live.correct,Retry.fired]
  cases h : Retry.Live.result i <;> cases a : e 0 with
  | none => decide
  | some b => cases b <;> decide

theorem accepted (g : Ready x west i) (l : Retry.Erasures e) (dense : Bool) (t : Nat) :
    test (runWith x e) dense t ↔ Retry.Live.Halts i ∧ e 0=none ∧
      ∃k,t=showAt k ∧ e (5*k+6)=none ∧ e (5*k+7)=none := by
  rw [auth g,get (connected g) e,←Retry.Live.correct]
  have z : (e 0).getD true=true ↔ e 0=none := by
    have a := l 0
    cases p : e 0 with
    | none => simp
    | some v => cases v <;> simp_all
  rw [z]
  apply and_congr_right
  intro h
  apply and_congr_right
  intro p
  apply exists_congr
  intro k
  have q := Retry.accepts (Retry.Live.result i) l (k+1)
  rw [(Retry.frame _ _ _).2.2.1,Retry.hit,decide_eq_true_eq,
      show 5*(k+1)+1=5*k+6 by omega,show 5*(k+1)+2=5*k+7 by omega] at q
  rw [q]
  simp [Retry.fired,p,h]

/-- Any number of missing copies before or between arrivals. -/
theorem recurring (g : Ready x west i) (l : Retry.Erasures e) (h : e 0=none)
    (p : ∀j,∃k,j≤k ∧ e (5*k+6)=none ∧ e (5*k+7)=none) (dense : Bool) :
    (∀u,∃t,u≤t ∧ test (runWith x e) dense t) ↔ Retry.Live.Halts i := by
  constructor
  · intro r
    obtain ⟨t,_,v⟩ := r 0
    exact ((accepted g l _ _).mp v).1
  intro r u
  obtain ⟨k,a,z⟩ := p u
  exact ⟨showAt k,by rw [formula];omega,(accepted g l _ _).mpr ⟨r,h,k,rfl,z⟩⟩

theorem all_ticks (g : Ready x west i) (dense : Bool) (t : Nat) :
    Beacon.Long.test Beacon.Long.count dense x t ↔ Retry.Live.Halts i ∧ ∃k,t=5542390+2709795*k := by
  have z : Retry.Erasures Serial.quiet := fun _ => by simp [Serial.quiet]
  rw [←Lamp.ordinary,←ordinary,accepted g z]
  simp [Serial.quiet,formula]

theorem physical (i : Nibble) (dense : Bool) (t : Nat) :
    Beacon.Long.test Beacon.Long.count dense (board i) t ↔ Retry.Live.Halts i ∧ ∃k,t=5542390+2709795*k :=
  all_ticks (supplied i) _ _

theorem earliest (g : Ready x west i) (e : Edits) (dense : Bool) (t : Nat)
    (p : ended (runWith x e) dense t) :
    (if dense then 5689358 else 5689353)≤t := by
  obtain ⟨u,rfl,q⟩ := p
  obtain ⟨_,_,k,rfl,_⟩ := (auth g e _ _).mp q
  rw [formula,delay]
  split <;> omega

theorem first (g : Ready x west i) (dense : Bool) :
    ended (run x) dense (if dense then 5689358 else 5689353) ↔ Retry.Live.Halts i := by
  constructor
  · rintro ⟨u,_,q⟩
    exact ((all_ticks g dense _).mp q).1
  intro h
  exact ⟨5542390,by cases dense <;> decide,(all_ticks g _ _).mpr ⟨h,0,rfl⟩⟩

end Rule30.TagRelay.Apex.Pin.Lamp.Live
