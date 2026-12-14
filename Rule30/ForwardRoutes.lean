import Rule30.ForwardRoutesPhysical

/-!
Arbitrarily remote four-cell return stations on one 38-cell seed.
A separate family of finite patches gives a sampled alarm on the
same stations. Changing one initial B disables the pulse for good.
Changing only D suppresses every date that used to fire.
-/
namespace Rule30.ForwardRoutes
open RingScan ForwardReach
open ForwardWall (Through Edge flipSite earlier)

theorem growing (seed : Bool) (i k : Nat) :
    let c := ForwardBalance.origin seed
    let b := farther c i
    12839+i≤b.d ∧ Operation (row c.x) b k ∧
    b.address (b.enter c.x (k+1))=(!b.address (b.enter c.x k)) := by
  obtain ⟨h,v⟩ := located (ForwardBalance.initial seed) i
  let c := ForwardBalance.origin seed
  let b := farther c i
  have a : Through c.x b.base b.d := fun _ _ => rfl
  have q : Through (b.visit c.x k) b.base b.d := h.circuit.retain a k
  have t : b.visit c.x (k+1)=steps (b.visit c.x k) b.period := b.slot.advance c.x k
  refine ⟨v,h.physical a k,?_⟩
  change b.address (b.input (b.visit c.x (k+1))) = (!b.address (b.input (b.visit c.x k)))
  rw [t,Board.address,Board.address,(h.invert q).2,Bool.not_xor]

def Board.armed (b : Board) :=
  b.panel.append (b.prepare ⟨b.request (some 1),false⟩)

def Board.off (b : Board) := flipSite b.armed.x (b.d+2)

def Beacon (x : Row) (b : Board) (t : Nat) :=
  ∃ k, t=b.period*k+b.route ∧ Pulse x b k

variable {b : Board} {z : Tape}

theorem Board.one (b : Board) : 1<b.loop := by
  have := b.bounds
  omega

theorem Active.armed (h : Active b) :
    Through b.armed.x b.base b.d ∧ b.input b.armed.x=b.request (some 1) := by
  let v : ForwardSwitch.Frame := ⟨b.request (some 1),false⟩
  have u : ForwardSwitch.Prepared b.panel b.armed.x (b.prepare v) :=
    ForwardSwitch.Active.install h (b.prepare v)
  have p : b.panel.view b.armed.x b.load=v :=
    (ForwardSwitch.frame_same ((recover u).time b.load)).trans (b.sown v).2
  exact ⟨u.low,congrArg ForwardSwitch.Frame.raw p⟩

theorem Active.fires (h : Active b) (k : Nat) :
    Pulse (row b.armed.x) b k ↔ k%b.loop=1 := by
  have v : b.valid (some 1) := by
    intro j e
    have p := Option.some.inj e
    rw [←p];exact b.one
  rw [h.alarm h.armed.1 v h.armed.2,Option.some.injEq,eq_comm]

theorem Active.disabled (h : Active b) :
    Through b.off b.base b.d ∧ ∀ k, ¬Pulse (row b.off) b k := by
  have r : ForwardCarry.Difference b.off b.armed.x ⟨b.d+1⟩ :=
    ⟨earlier _ (by dsimp;omega),by simp [ForwardCarry.Gate.site,Board.off,flipSite]⟩
  have a : Through b.off b.base b.d :=
    fun i e => (r.before i (by dsimp;omega)).trans (h.armed.1 i e)
  have q := (h.hit h.armed.1 1).1 ((h.fires 1).2 (Nat.mod_eq_of_lt b.one))
  have u : (!(b.input b.armed.x).a)=false := congrArg Cells.a q
  have v : (!(b.input b.armed.x).b)=true := congrArg Cells.b q
  have s : (b.input b.off).a=(b.input b.armed.x).a := (r.time b.load).before _ (Nat.le_refl _)
  have t : (b.input b.off).b=(!(b.input b.armed.x).b) := (r.time b.load).bit
  refine ⟨a,h.silent a ?_⟩
  rw [s,t,v]
  exact (show ∀ a : Bool, (!a)=false → a=true by decide) _ u

/-- D alone can prevent the event, with all other initial cells kept. -/
theorem veto (b : Board) (z : Tape) (k : Nat) (p : Pulse (row z) b k) :
    ¬Pulse (row (flipSite z (b.d+4))) b k := by
  let w := flipSite z (b.d+4)
  have r : ForwardCarry.Difference w z ⟨b.d+3⟩ :=
    ⟨earlier _ (by dsimp;omega),by simp [ForwardCarry.Gate.site,w,flipSite]⟩
  intro q
  unfold Pulse Board.shot at p q
  rw [ForwardWall.actual] at p q
  have m : steps z (b.period*k+b.route) (b.d+4)=true := congrArg Cells.d p
  have n : steps w (b.period*k+b.route) (b.d+4)=true := congrArg Cells.d q
  have u : steps w (b.period*k+b.route) (b.d+4)=(!steps z (b.period*k+b.route) (b.d+4)) :=
    (r.time _).bit
  rw [u,m] at n
  contradiction

theorem Active.firstAlarm (h : Active b) :
    Beacon (row b.armed.x) b (b.period+b.route) ∧
    (∀ t, t<b.period+b.route → ¬Beacon (row b.armed.x) b t) ∧
    (∀ t, ¬Beacon (row b.off) b t) := by
  refine ⟨⟨1,by rw [Nat.mul_one],(h.fires 1).2 (Nat.mod_eq_of_lt b.one)⟩,?_,?_⟩
  · rintro t e ⟨k,r,p⟩
    cases k with
    | zero =>
      have u := (h.fires 0).1 p
      rw [Nat.zero_mod] at u
      contradiction
    | succ k =>
      rw [Nat.mul_succ] at r
      omega
  · rintro t ⟨k,_,p⟩
    exact h.disabled.2 k p

theorem outside (seed : Bool) (n : Nat) :
    let b := farther (ForwardBalance.origin seed) (2*n)
    n<b.period ∧ Edge b.armed.x b.armed.f ∧ Edge b.off b.armed.f ∧
    (∀ k, Operation (row b.armed.x) b k ∧ Operation (row b.off) b k) ∧
    Beacon (row b.armed.x) b (b.period+b.route) ∧
    (∀ t, t<b.period+b.route → ¬Beacon (row b.armed.x) b t) ∧
    (∀ t, ¬Beacon (row b.off) b t) := by
  let c := ForwardBalance.origin seed
  let b := farther c (2*n)
  have g : ForwardBalance.Ready c := ForwardBalance.initial _
  have h : Active b := (located g (2*n)).1
  have p : n<b.period := by
    have a : c.f+12802+2*n≤b.slot.d := (located g (2*n)).2
    have e : b.slot.f=c.f := (g.place (2*n)).2.2
    have t := h.span
    dsimp only [ForwardBalance.Place.flight,ForwardBalance.Place.path,Link.flight] at t
    omega
  have l : Edge b.armed.x b.armed.f := (b.panel.ready _).edge
  have t : b.armed.f=b.d+4265 := rfl
  have r : Edge b.off b.armed.f := by
    constructor
    · rw [Board.off,flipSite,if_neg (by omega)]
      exact l.bit
    intro i u
    rw [Board.off,flipSite,if_neg (by omega)]
    exact l.after i u
  exact ⟨p,l,r,fun k => ⟨h.physical h.armed.1 k,h.physical h.disabled.1 k⟩,h.firstAlarm⟩

end Rule30.ForwardRoutes
