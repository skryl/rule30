import Rule30.PentaTollEyePeriod
import Rule30.PentaTollEyeAlarm
import Rule30.PentaTollStationCoupled

/-! The same logical slot as Station, now with an ordinary
east admission on the last landing of its predecessor. A
fresh input is taken on every subsequent logical slot. -/
namespace Rule30.Penta.Toll.Station.Driver
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
open Chart (Pair)
set_option Elab.async false
variable {Q : Type} (u : Driver Q)

def eyeDest (j h : Nat) (p : Pair) :=
  if h+1=u.D then Eye.launchState (xor p.1 (p.2 && u.control j))
  else (u.mode j (h+1)).addr p

def eyeCard (j h : Nat) : Eye.Card :=
  ⟨u.mode j h,u.eyeDest j h,decide (h+1=u.D)⟩

def eyeProgram : Eye.Program := fun k => u.eyeCard (k/u.D) (k%u.D)
def contacts (x : Row) (j : Nat) := if j=0 then false else Eye.bit x (u.D*j-1)

theorem cardEye (j h : Nat) (l : h<u.D) : u.eyeProgram (u.D*j+h)=u.eyeCard j h := by
  rw [eyeProgram,(u.index j h l).1,(u.index j h l).2]

theorem dataEye (w : Nat → Bool) (j h : Nat) (l : h<u.D) :
    Eye.data u.eyeProgram (u.vals w) (u.D*j+h)=Eye.addr (u.mode j h) (u.acc w j,w j) := by
  rw [Eye.data,u.cardEye _ _ l,u.valsAt _ _ _ l];rfl

theorem eyeZero (x : Row) : Eye.data u.eyeProgram (u.vals (u.contacts x)) 0=0 := by
  have a := u.dataEye (u.contacts x) 0 0 u.pos
  rw [Nat.mul_zero,Nat.zero_add] at a
  exact a

theorem eyeLaw (x : Row) : Eye.Law x u.eyeProgram (u.vals (u.contacts x)) := by
  intro k
  obtain ⟨j,h,rfl,l⟩ := u.splitTurn k
  rw [Eye.sent,u.cardEye _ _ l,u.valsAt _ _ _ l,eyeCard]
  dsimp only
  rw [eyeDest]
  by_cases e : h+1=u.D
  · rw [if_pos e,if_pos (decide_eq_true e)]
    refine ⟨_,rfl,?_⟩
    rw [Nat.add_assoc,e,←Nat.mul_succ,←Nat.add_zero (u.D*(j+1)),u.dataEye _ _ _ u.pos,acc]
    rw [show u.contacts x (j+1)=Eye.bit x (u.D*j+h) by
      rw [contacts,if_neg (by omega),Nat.mul_succ,show u.D*j+u.D-1=u.D*j+h by omega]]
    rfl
  rw [if_neg e,if_neg (by simp [e]),Nat.add_assoc,u.dataEye _ _ _ (by omega)]
  apply Eye.closed
  unfold mode
  simp only [Nat.succ_ne_zero,if_false]
  split
  · decide
  split
  · decide
  split <;> decide

theorem eyeMark (w : Nat → Bool) (k : Nat) :
    Eye.sent u.eyeProgram (u.vals w) k=2 ↔ mark u.cards (u.vals w) (k+1)=true := by
  have a : data u.cards (u.vals w) (k+1)=2 ↔ mark u.cards (u.vals w) (k+1)=true :=
    Mode.marked _ _
  rw [←a,←u.next]
  obtain ⟨j,h,rfl,l⟩ := u.splitTurn k
  rw [Eye.sent,u.cardEye _ _ l,u.cardsAt _ _ l,u.valsAt _ _ _ l,eyeCard,card]
  dsimp only
  rw [eyeDest,dest]
  split
  · cases xor (u.acc w j) (w j && u.control j) <;> decide
  rfl

theorem eyePeriod : Eye.Repeats u.eyeProgram 0 (u.D*u.c.size) := by
  refine ⟨u.repeated.1,?_⟩
  intro k _
  obtain ⟨j,h,rfl,l⟩ := u.splitTurn k
  have q : u.eyeDest (j+u.c.size) h=u.eyeDest j h := by
    funext p
    simp only [eyeDest,control,label,Pitch.phaseLetter,u.phaseMode]
  rw [show u.D*j+h+u.D*u.c.size=u.D*(j+u.c.size)+h by rw [Nat.mul_add];omega,
    u.cardEye _ _ l,u.cardEye _ _ l,eyeCard,eyeCard,u.phaseMode,q]

end Rule30.Penta.Toll.Station.Driver
