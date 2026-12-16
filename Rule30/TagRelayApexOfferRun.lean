import Rule30.TagRelayApexOffer

/-! Permanent reception, an unrestricted eastern half-line and
a common periodic western control. Eye's nine sensor samples
also suffice at this faster return period. -/
namespace Rule30.TagRelay.Apex.Offer
open Eye (phase alarm sync signal unique)
open Fixed (tone baseline)
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code place placed repeating limit)
open Routing.Op (LeftEq)
open Fir (view)

def layers : Nat → Row
  | 0 => fun _ => false
  | k+1 => issue (layers k)
def control : Row := fun j => if j<0 then layers ((-j).toNat/period+1) j else false
def install (east : Row) : Row := fun j =>
  if j<0 then control j else if j<29 then (code 5).testBit j.toNat else east (j-29)
def Armed (x : Row) (b : Bool) := Ready x control (phase b)
def observed (x : Row) (k : Nat) := sample (run x (period*k))
def state (x : Row) : Nat → Bool
  | 0 => false
  | k+1 => state x k || observed x k

variable {x : Row} {b : Bool} {k t : Nat}

theorem stabilized (n m : Nat) (j : Int) (l : j<0)
    (a : -j≤11961*↑n) (d : -j≤11961*↑m) : layers n j=layers m j := by
  induction n generalizing m j with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [layers,layers]
      apply same l
      intro u p q
      exact ih _ _ q (by omega) (by omega)

theorem installed : LeftEq control (issue control) := by
  intro j l
  rw [control,if_pos l,layers]
  apply same l
  intro u p q
  rw [control,if_pos q]
  exact stabilized _ _ _ q (by unfold period;omega) (by unfold period;omega)

theorem initial (east : Row) : Armed (install east) false := by
  constructor
  · intro j l
    rw [install,if_pos l]
  intro k l
  change k<29 at l
  rw [install,if_neg (by omega),if_pos (by omega),Int.zero_add]
  rfl

theorem openEast (east : Row) (j : Int) (l : 0≤j) : install east (29+j)=east j := by
  rw [install,if_neg (by omega),if_neg (by omega),show (29:Int)+j-29=j by omega]

theorem Armed.ready (g : Armed x b) : Ready x (issue control) (phase b) :=
  ⟨g.base.trans installed,g.word⟩

theorem Armed.next (g : Armed x b) : Armed (run x period) (b || sample x) := returned g.ready

theorem western : ∃a p,0<p ∧ a+p≤limit period period ∧ Birch.Exterior control a p := by
  have z : Armed (place control 5) false := placed _ _
  apply repeating (i:=5) (by decide) (by unfold period;omega)
  intro j l
  rw [view,Int.sub_self,Int.zero_add]
  exact z.next.base j l

theorem visit (g : Armed x false) (k : Nat) :
    Armed (run x (period*k)) (state x k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [Nat.mul_succ,run_add,state]
    exact ih.next

def offered (y : Row) := logic (y 84) (y 85) (y 86) (y 87)

theorem actual (x : Row) (k : Nat) :
    observed x k=offered (run x (period*k+11792)) := by rw [run_add];rfl

theorem holds (x : Row) (k : Nat) : state x k=true ↔ ∃j,j<k ∧ observed x j=true := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    rw [state,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨j,l,h⟩|h)
      · exact ⟨j,by omega,h⟩
      exact ⟨k,by omega,h⟩
    rintro ⟨j,l,h⟩
    by_cases a : j=k
    · exact .inr (a ▸ h)
    exact .inl ⟨j,by omega,h⟩

theorem Armed.hears (g : Armed x b) (l : t≤10828) :
    run x t sensor=Fixed.tone (phase b) t :=
  Beacon.hears (r:=plate) (n:=963) (y:=control) g.ready (by decide) l

theorem heartbeat (g : Armed x false) (k : Nat) :
    run x (period*k+2115) sensor=(!(state x k)) := by
  rw [run_add,(visit g k).hears (by decide)]
  cases state x k <;> decide +kernel

private theorem cover (d : Nat) (a : 1≤d) (b : d≤1837) :
    ∃j,(j=424 ∨ j=515 ∨ j=617 ∨ j=1006 ∨ j=1309 ∨ j=1612 ∨ j=1915) ∧
      d+22≤j ∧ j≤d+423 := by
  by_cases u : d≤402
  · exact ⟨424,by omega⟩
  by_cases v : d≤493
  · exact ⟨515,by omega⟩
  by_cases w : d≤595
  · exact ⟨617,by omega⟩
  by_cases x : d≤984
  · exact ⟨1006,by omega⟩
  by_cases y : d≤1287
  · exact ⟨1309,by omega⟩
  by_cases z : d≤1590
  · exact ⟨1612,by omega⟩
  exact ⟨1915,by omega⟩



theorem Armed.blank (g : Armed x b) (l : 22≤t) (u : t≤423) :
    run x t sensor=false := by
  rw [g.hears (by omega),tone,if_neg (by omega)]
  exact (by decide +kernel : ∀i : Fin 424,22≤i.val → baseline i.val=false) ⟨t,by omega⟩ l

theorem Armed.atZero (g : Armed x b) : alarm x 0 ↔ b=true := by
  unfold alarm signal sync
  dsimp
  rw [g.hears (by decide),g.hears (by decide),g.hears (by decide),
    g.hears (by decide),g.hears (by decide),g.hears (by decide),
    g.hears (by decide),g.hears (by decide),g.hears (by decide)]
  cases b <;> decide +kernel

theorem Armed.window (g : Armed x b) (l : t<period) :
    alarm x t ↔ b=true ∧ t=0 := by
  by_cases e : t=0
  · subst t;rw [g.atZero];simp
  refine iff_of_false ?_ (by omega)
  intro a
  by_cases p : t+617≤10828
  · have z := a.1
    rw [sync] at z
    rw [g.hears (by omega),g.hears (by omega),g.hears (by omega),g.hears (by omega)] at z
    exact Bool.noConfusion ((unique b t (by omega)).symm.trans z)
  have u := a.1
  simp only [sync,Bool.and_eq_true] at u
  obtain ⟨j,w,q,r⟩ := cover (period-t) (by omega) (by unfold period;omega)
  have v : run x (t+j) sensor=true := by
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact u.1.1.2
    · exact u.1.2
    · exact u.2
    · exact a.2.1
    · exact a.2.2.1
    · exact a.2.2.2.1
    exact a.2.2.2.2.1
  rw [show t+j=period+(t+j-period) by omega,run_add,g.next.blank (by omega) (by omega)] at v
  contradiction

theorem rolling (g : Armed x false) (t : Nat) :
    alarm x t ↔ ∃k,t=period*k ∧ ∃j,j<k ∧ observed x j=true := by
  constructor
  · intro w
    have h := Nat.div_add_mod t period
    have l : t%period<period := Nat.mod_lt _ (by decide)
    have a := (Eye.shift _ _ _).mp (h.symm ▸ w : alarm x (period*(t/period)+t%period))
    obtain ⟨b,c⟩ := ((visit g _).window l).mp a
    exact ⟨_,by omega,(holds x _).mp b⟩
  rintro ⟨k,rfl,a⟩
  exact (Eye.shift x (period*k) 0).mpr <| (visit g k).atZero.mpr ((holds x k).mpr a)

theorem repeated (g : Armed x false) (cutoff : Nat) :
    (∃t,cutoff≤t ∧ alarm x t) ↔ ∃j,observed x j=true := by
  constructor
  · rintro ⟨t,_,w⟩
    obtain ⟨_,_,j,_,h⟩ := (rolling g _).mp w
    exact ⟨j,h⟩
  rintro ⟨j,h⟩
  exact ⟨period*(j+1+cutoff),by unfold period;omega,
    (rolling g _).mpr ⟨_,rfl,j,by omega,h⟩⟩

end Rule30.TagRelay.Apex.Offer
