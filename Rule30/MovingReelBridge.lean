import Rule30.MovingReelGate

/-! The emitted bit at −1 becomes the high data bit of a fresh
seven-site gate 66 ticks later. Two new operands and an independent
program bit can be chosen without knowing the result. -/
namespace Rule30.MovingReel
open Packet Plan.Packed

def tag (b c s : Bool) :=
  (if b then if c then 0xf5a15e0 else 0xe668490
   else if c then 0x6839fca else 0x75a4fae) + s.toNat

def payload (a b c : Bool) :=
  join 1 78 0x149f50f299cc1ca22914
    (join 1 31 (gate a b c true) 0x1f1925df179d)

def seed (a b c u v s : Bool) := join 1 30 (tag u v s) (payload a b c)

def Ready (x : Row) (a b c u v s : Bool) := Has x (-132) 184 (seed a b c u v s)

def edit (x : Row) (e : Bool) : Row :=
  fun j => if j = -1 then x j ^^ e else x j

def change (y : Nat) (e : Bool) := if e then y ^^^ 2^120 else y

theorem patched {x : Row} {y : Nat} (h : Has x (-121) 163 y) (e : Bool) :
    Has (edit x e) (-121) 163 (change y e) := by
  intro i l
  cases e
  · simp [change,edit,h i l]
  change (y ^^^ 2^120).testBit i=_
  rw [Nat.testBit_xor,Nat.testBit_two_pow,h i l]
  by_cases b : i=120
  · subst i
    simp [edit]
  simp [edit,show (-121:Int)+↑i ≠ -1 by omega,show 120≠i by omega]

set_option Elab.async false in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem bridge : ∀ a b c u v s e : Bool, ∀ q : Fin 2,
    let y := evolve (join 1 184 (seed a b c u v s) q.val) 11
    agree 31 (evolve (change y e) 66) (gate (rule a b c ^^ e) u v s)=true :=
  by decide +kernel

variable {x : Row} {a b c u v s : Bool}

theorem Ready.initial (h : Ready x a b c u v s) : Has x (-24) 31 (gate a b c true) := by
  exact ((Has.split (m:=154) h).2.split (m:=76)).2.split (m:=45) |>.1

theorem Ready.first (h : Ready x a b c u v s) : run x 11 (-1)=rule a b c := by
  rw [show (-1:Int)=(-24:Int)+23 by decide]
  exact emit h.initial

theorem Ready.returned (h : Ready x a b c u v s) (e : Bool) :
    Has (run (edit (run x 11) e) 66) (-55) 31 (gate (rule a b c ^^ e) u v s) := by
  obtain ⟨q,r⟩ := extra h 1
  have m := patched (r.after (m:=163) 11 (by decide)) e
  exact (m.after (m:=31) 66 (by decide)).replace (by decide) (bridge a b c u v s e q)

end Rule30.MovingReel
