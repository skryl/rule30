import Rule30.PentaTollSwiftHoldSource

/-! Sample only groups congruent to 6 modulo 27. Their east
points lie strictly inside the relevant light cones. The extra
travel time is a geometric allowance, not a propagation proof. -/
namespace Rule30.Penta.Toll.Swift.Hold.Affine
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def select (g : Nat) := decide (g%27=6)
def rate := 5632496
def time (g : Nat) := rate*(g/27)-65
def site (g : Nat) : Int := if g/27=0 then 4 else 5632498*↑(g/27:Nat)-59
def east (x : Row) (g : Nat) := run x (time g) (site g)
def takeEast (g : Nat) := select g && Nine.fixed.fromEast (3*g+2)
def index (g : Nat) := g-Nine.fixed.period/3
def date (g : Nat) := if takeEast g then time g else length*(index g/3)+offset (index g%3)
def place (g : Nat) : Int := if takeEast g then site g else -1

theorem periodic (g : Nat) : takeEast (g+Nine.fixed.period/3)=takeEast g := by
  have a := Nine.fixed.divisible
  rw [takeEast,takeEast,(schedule g).1,select,select,
    show (g+Nine.fixed.period/3)%27=g%27 by omega]

theorem raw (x : Row) (g : Nat) : Uses select east x g=run x (date g) (place g) := by
  rw [date,place,Uses,←takeEast]
  split <;> rfl

theorem allowance (g : Nat) (a : select g=true) (b : 0<g/27) :
    time g+(site g-220).toNat+2503332=417222*g-344 ∧ 220≤site g := by
  rw [select,decide_eq_true_eq] at a
  rw [time,rate,site,if_neg (by omega)]
  omega

theorem inside (g : Nat) (l : 0<g) :
    date g+(place g-220).natAbs+300000≤417222*g-344 := by
  rw [date,place]
  split
  · rename_i a
    have b := ((Bool.and_eq_true _ _).mp a).1
    by_cases h : 0<g/27
    · have := allowance g b h
      omega
    rw [site,if_pos (by omega),time,rate]
    omega
  have a (i : Nat) : offset i≤69545 := by unfold offset;split <;> first | decide | split <;> decide
  have b := a (index g%3)
  unfold length index at *
  omega

variable (p : Two.CM.Table) (σ : Two.CM.State)

def sequence (i : Nat) := preload p σ (27*i+6)
def count := 2*(Nine.fixed.period/81*(encode p σ).length)
def payload := Preload.patch rate (sequence p σ) (count p σ)
def board := (stock Preload.zeros).row (payload p σ)

theorem size :
    (payload p σ).length=4*(Nine.fixed.period/81*(encode p σ).length) := by
  rw [payload,Preload.size,count]
  omega

theorem shrunk : 27*(payload p σ).length=(Hold.payload p σ).length := by
  rw [size,Hold.size,show Nine.fixed.period/3=27*(Nine.fixed.period/81) by
    have := Nine.fixed.divisible;omega,Nat.mul_assoc 27]
  omega

theorem initialized : Preload.stream rate (board p σ)=sequence p σ := by
  apply Preload.loaded
  · apply Bool.eq_false_iff.mpr
    intro h
    have b := Nine.fixed.pos
    have k := Nine.fixed.divisible
    obtain ⟨j,l,m⟩ := (Nine.fixed.seedBit_iff _ _).mp h
    have z := Nat.mul_le_mul_left Nine.fixed.period (show 1≤(encode p σ).length+j by omega)
    rw [Nat.mul_one] at z
    omega
  intro i l
  apply Bool.eq_false_iff.mpr
  intro h
  have b := ((Nine.fixed.seedBit_iff _ _).mp h).bounds
  have r : Nine.fixed.period*(encode p σ).length=
      81*(Nine.fixed.period/81*(encode p σ).length) := by
    rw [←Nat.mul_assoc,show 81*(Nine.fixed.period/81)=Nine.fixed.period by
      have := Nine.fixed.divisible;omega]
  rw [r] at b
  unfold count at l
  omega

theorem loaded : Fits (board p σ) cards := Hold.periodic.ready _ _

theorem content (g : Nat) (b : select g=true) : east (board p σ) g=preload p σ g := by
  rw [select,decide_eq_true_eq] at b
  have a := congrFun (initialized p σ) (g/27)
  rw [sequence,show 27*(g/27)+6=g by omega] at a
  rw [←a,east,time,site]
  split
  · rename_i l
    rw [l,Nat.mul_zero,Nat.zero_sub,run,Preload.stream]
    have z := (loaded p σ).data 0
    rw [Nat.mul_zero,run] at z
    exact z
  rw [Preload.readAt _ _ _ (by unfold rate;omega)]
  unfold rate
  congr 1
  omega

def Arrives (x : Row) :=
  ∀g,0<g → enabled g → run x (417222*g-344) 220=run x (date g) (place g)

theorem returns (h : Arrives (board p σ)) : Returns p σ (board p σ) := by
  apply equipped (loaded p σ) _ (content p σ)
  · intro g l a
    rw [sample,if_neg (by omega),raw]
    exact h g l a
  intro g q
  obtain ⟨v,i,r⟩ := (Nine.fixed.startRoot q).1
  exact decide_eq_true (Nine.fixed.residue r).1

theorem reduction (h : Arrives (board p σ)) :
    let x := board p σ
    (∀t,sparse (run x) t ↔ plate.fires (run x t)) ∧
    (plate.eventually x ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse (run x) t) ↔ Two.CM.Terminates p σ) :=
  stationary _ _ (returns p σ h)

end Rule30.Penta.Toll.Swift.Hold.Affine
