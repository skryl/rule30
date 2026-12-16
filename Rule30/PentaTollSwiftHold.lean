import Rule30.PentaTollSwiftHoldPreload
import Rule30.PentaTollSwiftHoldStation
import Rule30.PentaTollSwiftRepeatMux

/-! A fixed finite installation for arbitrary CM2 inputs. The
remaining physical condition compares one raw cell per enabled
group with one earlier raw cell. The choice is periodic, and the
three uses of the bit are proved inside an ordinary Rule 30 orbit. -/
namespace Rule30.Penta.Toll.Swift.Hold
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def slope := 208610
def source (x : Row) (g : Nat) :=
  if Nine.fixed.fromEast (3*g+2) then Preload.stream slope x g
  else voice x (g-Nine.fixed.period/3)

def enabled (g : Nat) := ∃r,r<3 ∧ Nine.fixed.openAt (3*g+r)=true
def Arrives (x : Row) := ∀g,0<g → enabled g → sample x g=source x g

theorem schedule (g : Nat) :
    Nine.fixed.fromEast (3*(g+Nine.fixed.period/3)+2)=Nine.fixed.fromEast (3*g+2) ∧
    (enabled (g+Nine.fixed.period/3) ↔ enabled g) := by
  have a := Nine.fixed.aligned
  have b (r : Nat) : 3*(g+Nine.fixed.period/3)+r=3*g+r+Nine.fixed.period*1 := by omega
  constructor
  · rw [b,Nine.fixed.fromEastPeriod]
  unfold enabled
  simp only [b,Nine.fixed.openPeriod]

theorem earlier (x : Row) (g : Nat) (h : 0<g) :
    let k := g-Nine.fixed.period/3
    source x g=(if Nine.fixed.fromEast (3*g+2)
      then run x (208610*g-65) (208612*(g:Int)-59)
      else run x (length*(k/3)+offset (k%3)) (-1)) ∧
    208610*g-65<417222*g-344 ∧ length*(k/3)+offset (k%3)<417222*g-344 ∧
    208612*(g:Int)-59-220=↑((417222*g-344)-(208610*g-65):Nat) := by
  dsimp only
  rw [source,slope,Preload.readAt _ _ _ (by omega),
    show (↑(208610*g:Nat):Int)+2*↑g-59=208612*(g:Int)-59 by omega]
  refine ⟨rfl,by omega,?_,by omega⟩
  have b (i : Nat) : offset i≤69545 := by unfold offset;split <;> first | decide | split <;> decide
  have z := b ((g-Nine.fixed.period/3)%3)
  unfold length
  omega

theorem zeroLamp {x : Row} (e : Fits x cards) : voice x 0=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have a := (Bool.and_eq_true _ _).mp (active e 0 h)
  exact Bool.false_ne_true a.2

variable (p : Two.CM.Table) (σ : Two.CM.State)

def encode := Triad.beginAt (Triad.instanceFor p σ)
def count := 2*(Nine.fixed.period/3*(encode p σ).length)
def preload := Nine.fixed.startBit (encode p σ)
def payload := Preload.patch slope (preload p σ) (count p σ)
def board := (stock Preload.zeros).row (payload p σ)

theorem size :
    (payload p σ).length=4*(Nine.fixed.period/3*(encode p σ).length) := by
  rw [payload,Preload.size,count]
  omega

theorem initialized : Preload.stream slope (board p σ)=preload p σ := by
  apply Preload.loaded
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨i,l,r⟩ := (Nine.fixed.start_iff _ _).mp h
    unfold Nine.Code.root at r
    omega
  intro i l
  apply Bool.eq_false_iff.mpr
  intro h
  have b := ((Nine.fixed.seedBit_iff _ _).mp h).bounds
  have r : Nine.fixed.period*(encode p σ).length=
      3*(Nine.fixed.period/3*(encode p σ).length) := by
    rw [←Nat.mul_assoc,show 3*(Nine.fixed.period/3)=Nine.fixed.period by
      have := Nine.fixed.aligned;omega]
  rw [r] at b
  unfold count at l
  omega

theorem loaded : Fits (board p σ) cards := periodic.ready _ _

theorem value (g : Nat) :
    source (board p σ) g=(preload p σ g || Nine.fixed.laterBit (voice (board p σ)) g) := by
  have a (k : Nat) (h : voice (board p σ) k=true) :
      Nine.fixed.openAt (k/3)=true := ((Bool.and_eq_true _ _).mp (active (loaded p σ) k h)).1
  have r := Nine.Code.single (encode p σ) a (3*g+2)
  have b := Nine.fixed.laterAt (voice (board p σ)) (3*g+2)
  rw [show (3*g+2)/3=g by omega] at b
  rw [Nine.Code.mux,←b] at r
  have t : Nine.fixed.laterBit (voice (board p σ)) g=voice (board p σ) (g-Nine.fixed.period/3) := by
    rw [Nine.Code.laterBit]
    split
    · rw [Nat.sub_eq_zero_of_le (by omega),zeroLamp (loaded p σ)]
    rfl
  rw [source,initialized,←t]
  exact r

theorem transport : Arrives (board p σ) ↔ Returns p σ (board p σ) := by
  constructor
  · intro h g a
    by_cases l : 0<g
    · rw [h _ l a,value]
      rfl
    rw [←show preload p σ=Nine.fixed.startBit (Triad.beginAt (Triad.instanceFor p σ)) by rfl,
      ←value,show g=0 by omega,sample,if_pos rfl,source]
    split
    · rfl
    rw [Nat.zero_sub,zeroLamp (loaded p σ)]
  intro h g _ a
  rw [value]
  exact h g a

theorem reduction (g : Arrives (board p σ)) :
    let x := board p σ
    (∀j,run x (length*j) 4=sample x (j/3)) ∧
    (∀t,sparse (run x) t ↔ plate.fires (run x t)) ∧
    (plate.eventually x ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse (run x) t) ↔ Two.CM.Terminates p σ) :=
  ⟨register _ _ ,stationary _ _ ((transport p σ).mp g)⟩

end Rule30.Penta.Toll.Swift.Hold
