import Rule30.CompassQueueFlareBeaconRun

/-! Both installations have fixed exterior periods. The selector
is the second input symbol with a zero default. The stated
language is the pair 10 and 11 plus arbitrary all-zero tapes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
open Pulse (Word)
open CTS (next)
open Fast (Clock)

def selector (w : Word) := w[1]?.getD false
def admissible (w : Word) := (∃ b,w=input b) ∨ true∉w

def encode (a p : Int) (f : Bool → Row) : Encoding where
  left := ⟨List.ofFn (fun i : Fin 143 => bit (46-↑i.val)),by rw [List.length_ofFn];decide⟩
  right := Watched.code.right
  start _ := a
  data w := List.ofFn fun i : Fin (p+25-a).toNat => f (selector w) (a+↑i.val)

theorem encoded {a p : Int} {f : Bool → Row} (w : Word)
    (h : ∀ b, Base (f b) a 47) (v : ∀ b, Fast.Top (f b) p (high b)) :
    (encode a p f).row w=f (selector w) := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  split
  · rename_i l
    rw [h _ _ l]
    simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    apply same
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show a+↑(i-a).toNat=i by omega]
  rename_i l
  rw [List.length_ofFn] at l
  have b := v (selector w) (i-p).toNat
  rw [show p+↑(i-p).toNat=i by omega] at b
  have z (j : Nat) : Watched.code.right.read j=false := by simp [Watched.code,Period.read]
  rw [b,z]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show high (selector w)<2^25 by cases selector w <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

variable (k : Nat) (w : Word)

def code := encode (border k) (pos k) (board k)

theorem placed : (code k).row w=board k (selector w) :=
  encoded w (wall k) (top k)

theorem starts (b : Bool) : (simulation k).Rel
    (CTS.initial (program k) (input b)) ((code k).row (input b)) := by
  rw [placed];exact init k b

theorem handle (h : admissible w) :
    Halts next (target k).marked (CTS.initial (program k) w) ↔ selector w=true := by
  rcases h with ⟨b,rfl⟩|e
  · exact source k b
  refine iff_of_false (runOff k e) ?_
  unfold selector
  cases w with
  | nil => decide
  | cons a w =>
    cases w with
    | nil => simp
    | cons b w => cases b <;> simp at e ⊢

theorem correct (h : admissible w) :
    Halts next (target k).marked (CTS.initial (program k) w) ↔
      alarm.eventually ((code k).row w) := by
  rw [placed,verdict,handle k w h]

theorem vacant : ∀ t,¬alarm.fires (run ((code k).row []) t) := by
  rw [placed]
  exact silent k

theorem singleton (b : Bool) :
    (code k).row (input b) (pos k+11)=b ∧
    ∀ i,i≠pos k+11 → (code k).row (input b) i=(code k).row (input false) i := by
  rw [placed,placed]
  refine ⟨inputCell k b,fun i l => ?_⟩
  rw [outside _ _ i l,outside _ _ i l]

namespace West
variable (m : Nat)

def code := encode (start k m) (origin k m) (launchRow k m)

theorem placed : (code k m).row w=launchRow k m (selector w) :=
  encoded w (wall k m) (highRay k m)

theorem starts (b : Bool) : (Couple.Answer.simulation (target k)).Rel
    (CTS.initial (program k) (input b)) ((code k m).row (input b)) := by
  rw [placed];exact init k m b

theorem correct (h : admissible w) :
    Halts next (target k).marked (CTS.initial (program k) w) ↔
      Prefix.alarm.eventually ((code k m).row w) := by
  rw [placed,verdict,handle k w h]

theorem vacant : ∀ t,¬Prefix.alarm.fires (run ((code k m).row []) t) := by
  rw [placed]
  exact fun t h => negative k m ⟨t,(Prefix.fires _).mp h⟩

end West
end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
