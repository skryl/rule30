import Rule30.CopperGuardSentinelClock

/-!
Combine the guarded source and the twelve-command fork. The
24 constituent commands have genuine physical moving parses.
After the final command, the zero guard will be absent exactly
when the source tape has emptied.
-/
namespace Rule30.Copper.GuardSentinel
open Rotor.Front.Pair.Compass
open CTS (Program)
open Pulse (Word)
open Queue.Binary (age parse)
open Queue.Flare.Focus.Path (live state successor)
open GuardFork (Socket)

variable (p : Program) (w : Word)

def socket := GuardFork.socket (program p) (guard w)
def input := GuardFork.input (program p) (guard w) true
def seed := GuardFork.initial (program p) (guard w) true
def carrier := (socket p w).sender (input p w)
def key (i : Nat) := GuardFork.inner (program p) (guard w) (2*i)
def strobe (i : Nat) := (socket p w).strobe (input p w) (key p w i)
def ray (i : Nat) := (carrier p w).tap (key p w i+1)-(socket p w).station
def whenAt (u : Nat) := (socket p w).period*u
def bit (i u : Nat) := Ruler.frame (seed p w) (whenAt p w u) (ray p w i)

theorem read (i u : Nat) : bit p w i u=sample (carrier p w) (key p w i) u := by
  rw [bit,seed,ray,socket,GuardFork.physical]
  rfl

theorem keyNext (i : Nat) : key p w (i+1)=key p w i+24 := by
  unfold key GuardFork.inner
  omega

theorem reaches (i : Nat) (e : live p w i) :
    live (socket p w).prog (input p w) (key p w i) :=
  GuardFork.high _ _ _ (visit p w i e)

theorem block (i : Nat) (e : live p w (i+1)) :
    ∀ r<24, GuardFork.Active (program p) (guard w) (key p w i+r) := by
  intro r h
  have g := reaches p w _ e
  rw [keyNext] at g
  exact GuardFork.activeSlot _ _ _ (fun j a => g _ (by omega))

theorem content (i : Nat) :
    (state (socket p w).prog (input p w) (key p w i)).tape=packed (state p w i).tape := by
  change (GuardFork.current (program p) (guard w) true (key p w i)).tape=_
  rw [key,GuardFork.execute,execute]
  rfl

theorem date (i : Nat) (h : live p w i) :
    (carrier p w).E+strobe p w i=age (key p w i) (packed (state p w i).tape) := by
  have a := (Queue.Binary.reaches (c:=carrier p w) rfl (reaches p w _ h)).2.1
  rw [content] at a
  exact a

theorem physical (i : Nat) (h : live p w i) :
    let q := socket p w
    let j := key p w i
    let row := fun z => Ruler.frame (seed p w) (whenAt p w (strobe p w i)) (z-q.station)
    parse (carrier p w) q.width row j (packed (state p w i).tape)=true := by
  have a := ((socket p w).genuine (input p w) (reaches p w _ h)).2
  rw [content] at a
  have z : (fun z => Ruler.frame (seed p w) (whenAt p w (strobe p w i))
      (z-(socket p w).station))=(carrier p w).row (strobe p w i) := by
    funext z
    rw [seed,socket,GuardFork.physical]
    rfl
  dsimp only
  rw [z]
  exact a

theorem duration (i : Nat) (h : live p w (i+1)) :
    (socket p w).strobe (input p w) (key p w i+1)=strobe p w i+3*2^key p w i := by
  let q := socket p w
  let v := input p w
  let j := key p w i
  have l := reaches p w _ h
  rw [keyNext] at l
  have g : live q.prog v (j+1) := fun r e => l _ (by unfold j at e;omega)
  have a := (Queue.Binary.reaches (c:=carrier p w) rfl g).2.1
  have d := date p w i (fun r e => h _ (by omega))
  obtain ⟨u,z⟩ : ∃ u, packed (state p w i).tape=false::u := by
    have e : (state p w i).tape≠[] := h i (by omega)
    cases f : (state p w i).tape with
    | nil => exact False.elim (e f)
    | cons b u => exact ⟨_,rfl⟩
  have y := (content p w i).trans z
  rw [z] at d
  change (carrier p w).E+q.strobe v (j+1)=age (j+1) (state q.prog v (j+1)).tape at a
  rw [successor,show (CTS.next (state q.prog v j)).tape=u by simp [CTS.next,show
      (state q.prog v j).tape=false::u from y]] at a
  have f : age j (false::u)+3*2^j=age (j+1) u := by
    rw [age,age,Queue.Binary.body,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 3,←Nat.mul_add]
    congr 1
    simp [Bool.toNat];omega
  rw [←f] at a
  change (carrier p w).E+strobe p w i=age j (false::u) at d
  change q.strobe v (j+1)=strobe p w i+3*2^j
  omega

end Rule30.Copper.GuardSentinel
