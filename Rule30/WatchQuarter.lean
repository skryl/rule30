import Rule30.WatchFarCode

/-!
The small alternating signal can belong to a four-state cycle.
Both binary digits are actual cells. The other digit receives a carry
at the same time as the first digit changes.
-/
namespace Rule30.Watched.Control.Twelve.Quarter

open Store

def pattern (u v : Bool) : Nat :=
  if u then if v then 0x1045997c353f else 0x140c57c353f
  else if v then 0xb5450073757 else 0x90e24073757

def Word (x : Nat) (u v : Bool) := x%2^45=pattern u v

variable {x : Nat} {u v : Bool}

theorem Word.tag (h : Word x u v) : Tag x u := by
  have e : ∀ a b : Bool, pattern a b%2^13=Twelve.pattern a := by decide
  unfold Tag
  rw [←e u v,←h]
  omega

theorem Word.value (h : Word x u v) : x.testBit 3=u ∧ x.testBit 28=v := by
  have e : ∀ a b : Bool, (pattern a b).testBit 28=b := by decide
  exact ⟨h.tag.value,(Match.same (n:=45) h _ (by decide)).trans (e _ _)⟩

theorem encode (u v : Bool) (extra : Nat) :
    Word (pattern u v+2^45*extra) u v := by
  have e : ∀ a b : Bool, pattern a b<2^45 := by decide
  have k := e u v
  unfold Word
  omega

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 10000 in
private theorem check : ∀ a b : Bool,
    Banks.check 57 (fun z => go 4 z%2^45==pattern (!a) (b ^^ a)) (plan (commands 6))
      [block (pattern a b)]=true := by decide +kernel

theorem Word.step (h : Word x u v) : Word (move x) (!u) (v ^^ u) := by
  have f : block x%2^57∈[block (pattern u v)] := by
    rw [List.mem_singleton,←h]
    unfold block
    omega
  have k := (certified _ (by decide) f (check u v)).2
  have j := initial (go 6 (block x)) (45+(plan (commands 4)).length)
  rw [time] at j
  have l : Match (go 4 (go 6 (block x))) (go 4 (go 6 (block x)%2^57)) 45 :=
    (Replay.transfer (commands 4) j).2
  rw [Word,move,(combined 6 4 _).2]
  exact l.clip.trans (beq_iff_eq.mp k)

end Rule30.Watched.Control.Twelve.Quarter
