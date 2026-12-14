import Rule30.QuickTwentyWave
import Rule30.QuickTwentyBridge

/-!
Two eighteen-tick commands steer the incoming pulse into a running
twenty-tick station. The first NAND answers the programmed function
and the next one answers its complement. Thus exactly one of the
first two optional instructions runs.
-/
namespace Rule30.Quick.Seven.Repeater
open Pace (Active result)
open Jump (read)
open Decade (Schedule)

def control (s : Bool) : Schedule := fun j =>
  ((if s then 0x3269 else (0x415d:Nat)).testBit j,(if s then 0x3db09 else (0x37e41:Nat)).testBit j)
def select (s : Bool) (x : Nat) := Decade.word x (control s) 18

abbrev Test (x : Nat) (s p : Bool) :=
  (∀ t : Fin 18,
     let u := Decade.word x (control s) t.val
     ((control s t.val).1||u.testBit 0)=((control s t.val).1||(control s t.val).2)) ∧
    25≤Twenty.depth x (control s) 37 18 ∧ Twenty.Bridge (select s x) (read s p)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 5000000 in
private theorem finite : ∀ s p : Bool, ∀ i : OptionIndex, Test (payload p i) s p :=
  by decide +kernel

theorem steer {x : Nat} {i : OptionIndex} {p : Bool} (h : Agree x (payload p i) 37) (s : Bool) :
    Decade.Accepts x (control s) 18 ∧ Twenty.Bridge (select s x) (read s p) := by
  have a := finite s p i
  have m := Twenty.track h (control s) 18
  refine ⟨?_,Twenty.carry (fun j l => m _ (Nat.lt_of_lt_of_le l a.2.1)) a.2.2⟩
  intro t l
  have e := Decade.agree (x:=x) (y:=payload p i) (n:=1) (t:=t) (control s)
    (fun _ v => h _ (by omega))
  unfold Decade.Matches
  rw [e 0 (by decide)]
  exact a.1 ⟨t,l⟩

end Rule30.Quick.Seven.Repeater
