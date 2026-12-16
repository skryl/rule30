import Rule30.CompassQueueFlareResendLimit

/-! Run the bit-parallel certificate across a 31-tick window. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend

open Fast (Clock Top)
open Center.Reverse (word short)
open Center (word_bit)
open Rounds (waits due testFlip)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false

open Center.Masks (full pre zeroes repeatBlock pre_step repeat_bit zeroes_bit full_bit)
open Port (Rest Waiting doubleLow firstDouble)
variable {x : Row} {a : Int} {j k n t : Nat}

def permits (x : Row) (a : Int) (v : Nat) :=
  v.testBit (word x (a+5) 18)=true

theorem accepts_iff : permits x a accepts ↔
    (x (a+10)=false → x (a+9)=false) := by
  have s := short x (a+5) 18
  rw [permits,accepts,Nat.testBit_or,Nat.testBit_xor,
    zeroes_bit (by decide) s,zeroes_bit (by decide) s,
    full_bit,decide_eq_true s,word_bit _ _ (by decide),word_bit _ _ (by decide),
    show a+5+↑(4:Nat)=a+9 by omega,show a+5+↑(5:Nat)=a+10 by omega]
  cases x (a+9) <;> cases x (a+10) <;> decide

theorem catches_iff : permits x a catches ↔
    (x (a+9)=false ∧ x (a+10)=false) := by
  have s := short x (a+5) 18
  rw [permits,catches,Nat.testBit_and,
    zeroes_bit (by decide) s,zeroes_bit (by decide) s,word_bit _ _ (by decide),
    word_bit _ _ (by decide),show a+5+↑(4:Nat)=a+9 by omega,
    show a+5+↑(5:Nat)=a+10 by omega]
  simp

theorem included (v : Waiting x a) : permits x a (admit 31) := by
  have h : permits x a allowed := by
    rw [permits,allowed,repeat_bit,show 2048*2^7=2^18 by decide,
      decide_eq_true (short ..),Bool.true_and,
      Port.shrink x (a+5) 18 11 (by decide)]
    exact v.2
  have p := congrArg (fun z : Nat => z.testBit (word x (a+5) 18)) certified
  dsimp only at p
  rw [Nat.testBit_and,show allowed.testBit (word x (a+5) 18)=true from h,
    Bool.true_and] at p
  exact p

theorem safe (w : Waiting x a) (e : ∀ u<31,run x u (a+4)=frameBit u)
    (p : ∀ i<2,¬doubleLow x a i) : data x a 2 → opened x a 2 := by
  have forward (i : Nat) (l : i≤31) : permits (run x i) a (admit (31-i)) := by
    induction i with
    | zero => exact included w
    | succ i ih =>
      have q := ih (by omega)
      rw [show 31-i=30-i+1 by omega,admit] at q
      have s : permits (run x i) a (pre 18 (frameBit i) (admit (30-i))) := by
        rw [show 30-(30-i)=i by omega] at q
        split at q
        · rename_i u
          rw [permits,Nat.testBit_or,Bool.or_eq_true] at q
          rcases q with q|q
          · have v := (catches_iff (x:=run x i) (a:=a)).mp q
            rcases show i=9 ∨ i=20 by omega with rfl|rfl
            · exact False.elim (p 0 (by decide) v)
            exact False.elim (p 1 (by decide) v)
          exact q
        exact q
      rw [←e i (by omega)] at s
      have v := pre_step (run x i) (a+4) 18 (admit (30-i))
        (by rw [show a+4+1=a+5 by omega];exact s)
      rw [show a+4+1=a+5 by omega] at v
      rw [show 31-(i+1)=30-i by omega]
      exact v
  exact (accepts_iff (x:=run x 31) (a:=a)).mp (forward 31 (by decide))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend
