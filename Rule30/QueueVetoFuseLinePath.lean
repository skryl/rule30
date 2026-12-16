import Rule30.QueueVetoFuseLine

/-! A one-bit relay independent of any exterior cells to its east.
A deviation from the background at the current site, with the
background intact to its west, crosses the next thirteen cells in
26 ticks and restores exactly the same interface. -/
namespace Rule30.QueueVeto.FuseLine
open Rotor.Front.Pair.Compass.Queue.Flare
open Drift.Meet (Sent selected pos station basePos incoming mask)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (slide slideRun slideWord)
open Mill.Socket (bare)
open Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay (Contact)
open Center.Reverse (word)
set_option maxRecDepth 4096
set_option Elab.async false

def pristine (x : Row) (s : Int) := ∀ i<s,x i=bit (66+(i-s))
def live (x : Row) (s : Int) := pristine x s ∧ x s=false
def front (s : Int) (t : Nat) := center (s+7) (19+t)

def ribbon (t : Nat) : Nat :=
  [0x2020202,0x10100010,0x40404040,0x800080,0x1010100,0x2020000,0x8008000,
   0x10001,0x1010001,0x2020002,0x4044004,0x40404040,0x4040404,0x10101000,
   0x800080,0x20002,0x4040004,0x40404000,0x40004,0x40004000,0x40004,
   0x20002000,0x200020,0x1000100,0x10001000,0x8000].getD t 0

def envelope (x : Row) (s : Int) (t : Nat) :=
  Band x (front s t) (phase (19+t)) 5 (ribbon (t%26))

set_option maxHeartbeats 2000000 in
theorem verified : ∀ i : Fin 26,
    Valid (phase (19+i.val)) (decide ((19+i.val)%2=1)) 5 (ribbon i.val)
      (ribbon ((i.val+1)%26)) := by decide +kernel

variable {x : Row} {s : Int} {t : Nat}

theorem start (h : live x s) : envelope x s 0 := by
  rw [envelope,show front s 0=s-2 by unfold front center;omega]
  refine ⟨fun i e => (h.1 _ (by omega)).trans (same (by unfold phase;omega)),?_⟩
  have a : x (s-2)=true := by rw [h.1 _ (by omega),same (j:=64) (by omega)];decide
  have b : x (s-1)=false := by rw [h.1 _ (by omega),same (j:=65) (by omega)];decide
  have c : ∀ i : Fin 32,i.val.testBit 0=true → i.val.testBit 1=false →
      i.val.testBit 2=false → (ribbon 0).testBit i.val=true := by decide +kernel
  apply c ⟨word x (s-2) 5,Center.Reverse.short ..⟩
  all_goals dsimp only;rw [Center.word_bit _ _ (by decide)]
  · simpa using a
  · rwa [show s-2+↑(1:Nat)=s-1 by omega]
  rw [show s-2+↑(2:Nat)=s by omega];exact h.2

theorem step (h : envelope x s t) : envelope (Rule30.step x) s (t+1) := by
  have z := verified ⟨t%26,by omega⟩
  dsimp only at z
  have u : Band x (front s t) (phase (19+t%26)) 5 (ribbon (t%26)) :=
    Band.phase h (by rw [modulo,modulo (19+t%26),show (19+t)%26=(19+t%26)%26 by omega])
  have v := u.next z
  have e : front s t-back (decide ((19+t%26)%2=1))=front s (t+1) := by
    unfold front center back
    split <;> simp_all only [decide_eq_true_eq] <;> omega
  rw [e,show (t%26+1)%26=(t+1)%26 by omega] at v
  apply v.phase
  rw [modulo (19+(t+1)),show (19+(t+1))%26=(19+t%26+1)%26 by omega,←modulo]
  unfold phase back
  split <;> simp_all only [decide_eq_true_eq] <;> omega

theorem path (h : live x s) (t : Nat) : envelope (run x t) s t := by
  induction t with
  | zero => exact start h
  | succ t ih => exact step ih

theorem renew (h : live x s) (n : Nat) :
    live (run x (26*n)) (s-13*↑n) := by
  have z := path h (26*n)
  let k := s-13*↑n
  let y := run x (26*n)
  have g : Band y (k-2) (phase (19+26*n)) 5 (ribbon 0) := by
    rw [envelope,show front s (26*n)=k-2 by unfold front center k;omega,
      show 26*n%26=0 by omega] at z
    exact z
  have c : ∀ i : Fin 32,(ribbon 0).testBit i.val=true →
      i.val.testBit 0=true ∧ i.val.testBit 1=false ∧ i.val.testBit 2=false := by decide +kernel
  have u := c ⟨word y (k-2) 5,Center.Reverse.short ..⟩ g.2
  dsimp only at u
  rw [Center.word_bit _ _ (show 0<5 by decide),Center.word_bit _ _ (show 1<5 by decide),
    Center.word_bit _ _ (show 2<5 by decide),show k-2+↑(0:Nat)=k-2 by omega,
    show k-2+↑(1:Nat)=k-1 by omega,show k-2+↑(2:Nat)=k by omega] at u
  change live y k
  refine ⟨?_,u.2.2⟩
  intro i e
  by_cases a : i<k-2
  · rw [g.1 _ a];exact same (by unfold phase;omega)
  rcases (show i=k-2 ∨ i=k-1 by omega) with rfl|rfl
  · rw [u.1,same (j:=64) (by omega)];decide
  rw [u.2.1,same (j:=65) (by omega)];decide

end Rule30.QueueVeto.FuseLine
