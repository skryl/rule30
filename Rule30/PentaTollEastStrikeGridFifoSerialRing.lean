import Rule30.TransitFilmPass
import Rule30.Locality

/-! The encoded zero letter has period 16. After 30 ticks it enters
an orbit that rotates one site every 376 ticks. The initial pattern
is outside that orbit and can never return. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Ring
open Transit.Film (roll roll_bit)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 900

def advance (w : Nat) := (roll 16 15 w ^^^ (w ||| roll 16 1 w)) % 2^16
def value : Nat → Nat
  | 0 => 0x5557
  | t+1 => advance (value t)
def plane (w : Nat) : Row := fun i => w.testBit (i%16).toNat
def initial := plane 0x5557
def shift (x : Row) : Row := fun i => x (i-1)

theorem one (w : Nat) : Rule30.step (plane w)=plane (advance w) := by
  funext i
  have h : (i%16).toNat<16 := by omega
  rw [Rule30.step,plane,plane,plane,plane,advance,Nat.testBit_mod_two_pow,decide_eq_true h,
    Bool.true_and,Nat.testBit_xor,Nat.testBit_or,roll_bit (by decide) _ _ h,
    roll_bit (by decide) _ _ h,show (15+(i%16).toNat)%16=((i-1)%16).toNat by omega,
    show (1+(i%16).toNat)%16=((i+1)%16).toNat by omega]
  rfl

theorem all (t : Nat) : run initial t=plane (value t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih,one,value]

theorem commutes (x : Row) (t : Nat) : run (shift x) t=shift (run x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,ih]
    funext i
    rw [Rule30.step,shift,shift,shift,shift,Rule30.step,show i+1-1=i-1+1 by omega]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 6500000 in
theorem checks : value 30=0xc7dc ∧ value 376=0x411d ∧ value 406=0x8fb9 := by
  decide +kernel

theorem shiftAfter : run initial 406=shift (run initial 30) := by
  rw [all,all,checks.1,checks.2.2]
  have a : ∀i : Fin 16,(0x8fb9:Nat).testBit i.val=(0xc7dc:Nat).testBit ((15+i.val)%16) :=
    by decide +kernel
  funext i
  exact (a ⟨(i%16).toNat,by omega⟩).trans (congrArg (0xc7dc:Nat).testBit
    (show (15+(i%16).toNat)%16=((i-1)%16).toNat by omega))

theorem different : run initial 376≠shift initial := by
  rw [all,checks.2.1]
  intro e
  have z := congrFun e 0
  change true=false at z
  contradiction

theorem late {t : Nat} (l : 30≤t) : run initial t≠initial := by
  intro e
  apply different
  have u := congrArg (fun x => run x (t-30)) shiftAfter
  change run (run initial 406) (t-30)=run (shift (run initial 30)) (t-30) at u
  rw [←run_add,commutes,←run_add,Nat.add_sub_of_le l,
    show 406+(t-30)=t+376 by omega,run_add,e] at u
  exact u

theorem never {t : Nat} (l : 0<t) : run initial t≠initial := by
  intro e
  have u (k : Nat) : run initial (t*k)=initial := by
    induction k with
    | zero => rw [Nat.mul_zero];rfl
    | succ k ih => rw [Nat.mul_succ,run_add,ih,e]
  exact late (t:=t*30) (by omega) (u 30)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Ring
