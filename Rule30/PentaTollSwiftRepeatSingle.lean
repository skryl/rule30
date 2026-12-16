import Rule30.PentaTollSwiftRepeatResult
import Rule30.PentaTollSwiftRepeatTick
import Rule30.PentaTollSwiftRepeatMux

/-! An explicit statement of the assistance used on this very film.
Every assigned value is one earlier cell, or the initial zero
before the first return. The source choice and every admission
decision are periodic and fixed before any finite input is chosen. -/
namespace Rule30.Penta.Toll.Swift.Nine.Repeat
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def east (X : Film) (j : Nat) := X (69534*j-63) (69540*(j:Int)-61)
def taps (X : Film) (k : Nat) := X (length*(k/3)+offset (k%3)) (-1)
def source (X : Film) := fixed.mux (east X) (taps X)

theorem earlier (j : Nat) (l : 0<j) :
    69534*j-63<length*j-344 ∧
    (fixed.period≤j →
      let k := (j-fixed.period)/3
      length*(k/3)+offset (k%3)<length*j-344) := by
  have a := fixed.pos
  have b (i : Nat) : offset i≤69545 := by unfold offset;split <;> first | decide | split <;> decide
  have z := b (((j-fixed.period)/3)%3)
  unfold length
  constructor
  · omega
  intro _
  dsimp only
  omega

variable (p : Two.CM.Table) (σ : Two.CM.State)

theorem visible : screen (board p σ)=Port.film cards fixed.period (initial p σ) (stream p σ) := by
  unfold screen
  rw [initialized]
  rfl

theorem entrance : stream p σ 0=board p σ := by
  rw [stream,station,Port.play]

theorem eastAt (j : Nat) (l : 0<j) :
    east (screen (board p σ)) j=initial p σ j := by
  rw [east,visible,←(running p σ).input _ l,entrance,initialized]

theorem lamps : taps (screen (board p σ))=Port.lamps (stream p σ) := by
  funext k
  rw [taps,visible,←Port.feeds]

theorem assigned (j : Nat) (l : 0<j) (a : fixed.openAt j=true) :
    screen (board p σ) (length*j-344) 220=source (screen (board p σ)) j := by
  have r : ∀k,Port.lamps (stream p σ) k=true → fixed.openAt (k/3)=true := by
    intro k z
    have g := (running p σ).active k z
    rw [invited,Code.filter,Bool.and_eq_true] at g
    exact g.1
  have b : source (screen (board p σ)) j=
      Port.raw (initial p σ) fixed.period (stream p σ) j := by
    rw [source,lamps,Code.mux,eastAt p σ j l]
    exact Code.single (encode p σ) r j
  cases j with
  | zero => contradiction
  | succ j =>
    rw [b,visible,Nat.mul_succ,show length*j+length-344=length*j+138730 by unfold length;omega]
    exact Port.assigned _ _ _ _ a

theorem unedited :
    screen (board p σ)=run (board p σ) ↔
      Port.Arrives cards fixed.period (initial p σ) (stream p σ) := by
  have h := (running p σ).unedited
  rw [entrance] at h
  rw [visible]
  exact h

end Rule30.Penta.Toll.Swift.Nine.Repeat
