import Rule30.PentaTollStationSelect

/-! All physical label transitions are functions of the
within-slot address and the current control token alone. -/
namespace Rule30.Penta.Toll.Station.Driver
open Rule30.Two.Feedback hiding period
open Chart (Pair)
set_option Elab.async false
variable {Q : Type} (u : Driver Q)

def dest (j h : Nat) (p : Pair) :=
  if h+1=u.D then Tern.phase (xor p.1 (p.2 && u.control j))
  else (u.mode j (h+1)).addr p

def card (j h : Nat) : Card :=
  ⟨u.mode j h,u.dest j h,decide (h=0) && u.initial j⟩

def cards : Cards := fun k => u.card (k/u.D) (k%u.D)

def vals (w : Nat → Bool) : Values := fun k => (u.acc w (k/u.D),w (k/u.D))

theorem splitTurn (k : Nat) : ∃j h,k=u.D*j+h ∧ h<u.D :=
  ⟨k/u.D,k%u.D,(Nat.div_add_mod k u.D).symm,Nat.mod_lt _ u.pos⟩

theorem index (j h : Nat) (l : h<u.D) :
    (u.D*j+h)/u.D=j ∧ (u.D*j+h)%u.D=h := by
  rw [Nat.mul_add_div u.pos,Nat.div_eq_of_lt l,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt l]
  trivial

theorem cardsAt (j h : Nat) (l : h<u.D) : u.cards (u.D*j+h)=u.card j h := by
  rw [cards,(u.index j h l).1,(u.index j h l).2]

theorem valsAt (w : Nat → Bool) (j h : Nat) (l : h<u.D) :
    u.vals w (u.D*j+h)=(u.acc w j,w j) := by
  rw [vals,(u.index j h l).1]

theorem dataAt (w : Nat → Bool) (j h : Nat) (l : h<u.D) :
    data u.cards (u.vals w) (u.D*j+h)=(u.mode j h).addr (u.acc w j,w j) := by
  rw [data,u.cardsAt _ _ l,u.valsAt _ _ _ l];rfl

theorem answerAt (w : Nat → Bool) (j h : Nat) (l : h<u.D) :
    answer u.cards (u.vals w) (u.D*j+h)=(w j && u.test j h (u.acc w j)) := by
  rw [answer,u.cardsAt _ _ l,u.valsAt _ _ _ l]
  exact u.emits _ _ _

theorem markAt (w : Nat → Bool) (j h : Nat) (l : h<u.D) :
    mark u.cards (u.vals w) (u.D*j+h)=
      (decide (h=1) && u.alert j && w j && !(u.acc w j)) := by
  rw [mark,u.cardsAt _ _ l,u.valsAt _ _ _ l]
  exact u.alarms _ _ _

theorem zero (w : Nat → Bool) : data u.cards (u.vals w) 0=0 := by
  have e := u.dataAt w 0 0 u.pos
  rw [Nat.mul_zero,Nat.zero_add] at e
  exact e

theorem next (w : Nat → Bool) (k : Nat) :
    (u.cards k).dest (u.vals w k)=data u.cards (u.vals w) (k+1) := by
  obtain ⟨j,h,rfl,l⟩ := u.splitTurn k
  rw [u.cardsAt _ _ l,u.valsAt _ _ _ l,card]
  change u.dest j h _=_
  rw [dest,Nat.add_assoc]
  split
  next e =>
    rw [e,←Nat.mul_succ,←Nat.add_zero (u.D*(j+1)),u.dataAt _ _ _ u.pos]
    change Tern.phase (xor (u.acc w j) (w j && u.control j))=Tern.phase (u.acc w (j+1))
    rw [acc]
  next e => rw [u.dataAt _ _ _ (by omega)]

end Rule30.Penta.Toll.Station.Driver
