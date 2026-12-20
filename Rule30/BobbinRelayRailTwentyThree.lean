import Rule30.BobbinRelayRailTwinCheck
import Rule30.BobbinRelayRailFifteenGrowthBits

/-!
A 23-trit incoming pulse returns, with a fixed rotation, at the other
end of a 242-ray piece. Inside the piece, one pulse changes the raw
word and two restore it. Ray seven distinguishes the two words.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 24000000

def u := digits "12120021212121212120222"
def v := digits "12022212120021212121212"
def width := 242

def word (b : Bool) : Nat := if b then
  0x2ac246039f8bc2200233fb227280de3858988e448758e83f49e1ef62c06d1 else
  0x2824c7b0392a0cda7c25575e78b61ddd924a16428b7d12bcf51837ce93951

def plate (b : Bool) := (word b).testBit
abbrev train := Fifteen.Branch.Pick.Short.Twin.train
def phase (b : Bool) (k : Nat) := b ^^ (k%2==1)

theorem phase_succ (b : Bool) (k : Nat) : phase b (k+1)=phase (!b) k := by
  unfold phase
  by_cases h : k%2=1
  · simp [h,show (k+1)%2=0 by omega]
  simp [show k%2=0 by omega,show (k+1)%2=1 by omega]

theorem rotation : v=u.drop 17 ++ u.take 17 := by decide +kernel

theorem bit (b : Bool) : plate b 7=b := by cases b <;> decide +kernel

theorem march (b : Bool) : walk u (plate b) width=v := by cases b <;> decide +kernel

private theorem packed (b : Bool) :
    Repeat.manyBits u (word (!b)) % 2^width=word b % 2^width := by
  cases b <;> decide +kernel

theorem restore (b : Bool) (i : Fin width) :
    fillTrace u (plate (!b)) i.val=plate b i.val := by
  have e := congrArg (fun z : Nat => z.testBit i.val) (packed b)
  simpa only [plate,Repeat.many_ok,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and] using e

variable {x : Tape} {n k : Nat} {t : Trace} {b : Bool}

theorem flip (h : At x n u) (w : Window x n width (plate b)) :
    At x (n+width) v ∧ Window (passes x 23) n width (plate (!b)) :=
  ⟨(w.sweep h).trans (march b),w.cycle h (restore b)⟩

theorem cross (h : At x n (train u t k)) (w : Window x n width (plate b)) :
    At x (n+width) (train v [] k) ∧
    At (passes x (23*k)) n t ∧
    Window (passes x (23*k)) n width (plate (phase b k)) := by
  induction k generalizing x b with
  | zero => cases b <;> exact ⟨rfl,h,w⟩
  | succ k ih =>
    obtain ⟨a,c⟩ := At.take (a:=u) (b:=train u t k) h
    obtain ⟨p,q⟩ := flip a w
    obtain ⟨r,s,d⟩ := ih c q
    rw [Nat.mul_succ,Nat.add_comm (23*k),passes_add,phase_succ]
    exact ⟨p.extend r,s,d⟩

theorem internal (h : At x n (train u t k)) (w : Window x n width (plate b)) :
    passes x (23*k) (n+7)=phase b k :=
  ((cross h w).2.2 7 (by decide)).trans (bit _)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree
