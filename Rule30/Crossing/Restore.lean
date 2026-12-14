import Rule30.Crossing.Switch

/-!
The 28-tick passage writes a second copy of the complete interface.
All three intermediate values can be changed independently. For all
of them the output packet needs no assumption on its right exterior,
and the entire left exterior agrees with the unedited calculation.
-/
namespace Rule30.PhaseReader.Memory.Route.Switch
open Packet Plan.Packed Routing Strip

def residual (u : Bool) : Op :=
  ⟨25,42,if u then 0x19158e48fdb else 0x1d158e48fdb,0⟩

private def main : List Bool := [true,true,true,true,true,true,true,true,true,false]
private def left0 : List Bool :=
  [true,false,true,true,false,true,true,true,true,false,false]
private def left1 : List Bool :=
  [false,false,true,true,true,true,false,true,true,true,false]
private def send0 : List Bool := [false,true,true,true,true,true,true,true,true]
private def send1 : List Bool := [true,false,true,true,true,true,true,true,true]

theorem safe : Protected block :=
  protects (bs:=main) (by decide) (by decide +kernel)

theorem guard (u : Bool) : Protected (residual u) := by
  cases u
  · exact protects (bs:=left0) (by decide) (by decide +kernel)
  · exact protects (bs:=left1) (by decide) (by decide +kernel)

variable {x y : Row} {u v : Bool}

private theorem sameNext {j : Int} (h : Same x y j) (b : Bool) :
    Same (front x 1) (front (tap y j b) 1) (j-2) := by
  intro i hi
  apply light_cone
  intro k _ le
  simp [tap,show k ≠ j by omega,h k (by omega)]

theorem clean (x : Row) (a b c : Bool) :
    Same (front x 3) (result x a b c) 0 := by
  have h : Same (send x) (send x) 4 := fun _ _ => rfl
  have q : Same (front (send x) 1) (receive x a) 2 := sameNext h a
  have p : Same (front (front (send x) 1) 1) (read x a b) 0 := sameNext q b
  rw [send,← combine,← combine] at p
  intro i hi
  simp [result,tap,show i ≠ 0 by omega,p i hi]

theorem present (cmd : block.Present x) (h : bank x u v) :
    (residual u).Present (front x 3) := by
  have z : Has x (-42) (42+6) (join 1 42 block.bits (packet u v)) :=
    Has.append cmd (by rw [show -(42:Int)+↑(42:Nat)=0 by omega];exact h)
  have p := (z.after (m:=42) 3 (by decide)).replace
    (m:=42) (b:=(residual u).bits) (by decide) (by cases u <;> cases v <;> decide +kernel)
  intro i hi
  rw [p _ hi,front]
  congr 1;change _= -(42:Int)+_+_;omega

theorem before (cmd : block.Present x) (h : bank x u v) (a b c : Bool) :
    (residual u).Present (result x a b c) := by
  intro i hi
  rw [← clean x a b c _ (by change -(42:Int)+↑i < 0;change i < 42 at hi;omega)]
  exact present cmd h _ hi

theorem armed (cmd : block.Present x) (h : bank x u v) (a b c : Bool) :
    bank (atSite (front (result x a b c) 2) (-42)) true true := by
  have p := ((before cmd h a b c).after (m:=6) 2 (by change _≤42;decide)).replace
    (m:=6) (b:=packet true true) (by decide) (by cases u <;> decide +kernel)
  intro i hi
  rw [p _ hi,atSite,front]
  congr 1;change -(42:Int)+_+_= _;omega

theorem restored (cmd : block.Present x) (h : bank x u v) (a b c : Bool) :
    Same (block.turn x) (deliver x a b c) 0 := by
  have e := guard u (present cmd h) (clean x a b c)
  rw [Connect.turn_eq,Connect.turn_eq,← combine] at e
  rw [Connect.turn_eq]
  exact e

theorem written (cmd : (residual u).Present x) {q : Bool} (bit : x 0 = q) :
    bank (after x) (low u q) (high u q) := by
  have h : Has x 0 1 q.toNat := by
    intro i hi
    rw [show i=0 by omega,show (0:Int)+↑(0:Nat)=0 by omega,bit]
    cases q <;> decide
  cases u <;> cases q
  · exact moved cmd h (bs:=send0) (by decide) (by decide +kernel)
  · exact moved cmd h (bs:=send1) (by decide) (by decide +kernel)
  · exact moved cmd h (bs:=send0) (by decide) (by decide +kernel)
  · exact moved cmd h (bs:=send1) (by decide) (by decide +kernel)

theorem delivered (cmd : block.Present x) (h : bank x u v) (a b c : Bool) :
    let q := message u v a b c
    bank (deliver x a b c) (low u q) (high u q) :=
  written (before cmd h a b c) (h.writes a b c).2.2.2

end Rule30.PhaseReader.Memory.Route.Switch
