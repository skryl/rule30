import Rule30.TwoReachMonitorScreen

/-!
After a low command and one more arbitrary command the register has
an autonomous eleven-cell extension. There are six words. The two
forms of register 2 expose the preceding command at bit 10, and the
next transition merges both forms. The other four words are unique.
-/
namespace Rule30.Two.Reach.Monitor.Wide
open Feedback.Five
open Recurrent Packet Plan.Packed Stride
variable {x y : Row} {s : State} {b : Bool}

def word (previous : Bool) (s : State) :=
  [1102,1262,if previous then 26 else 1050,562,1970][s.val]!

theorem low_bits (a : Bool) (s : State) : agree 8 (word a s) (packet s)=true := by
  decide +revert +kernel

theorem memory (a : Bool) : (word a 2).testBit 10=(!a) := by cases a <;> rfl

private def bootWord (s : State) := [562,946,1102,238,1050][s.val]!
private def bootSize (s : State) := [11,10,11,10,11][s.val]!

private def bootPlan (s : State) := Stride.parse ([
  "333131333333133","11333313313333113","11333133311333313",
  "131333333333313","313333331313333"][s.val]!)

private def secondPlan (b : Bool) (s : State) := Stride.parse ([
  "333313333331133","333333113333313","133313333333133","133333313333331","331333333133313",
  "113333333333133","3333333333333","133333333133313","133333333331133","331133333333331"
  ][5*b.toNat+s.val]!)

private def steadyPlan (a b : Bool) (s : State) := Stride.parse ([
  "133313333333133","313333313333331","331333333133313",
  "333313333331133","333333113333313","133333333133313",
  "133333333133313","3333333333333","331133333333331",
  "113333333333133","3333333333333","113333333333331"
  ][6*b.toNat+(if a && s==2 then 5 else s.val)]!)

def initial (b : Bool) (v : Nat) := join 1 57 (Front.block b) v

private def valid (plan : List Bool) (b : Bool) (n v m w : Nat) :=
  decide (elapsed plan=39) && checkSteps w m (57+n) (initial b v) plan

private theorem boot (s : State) :
    valid (bootPlan s) false 8 (packet s) (bootSize s) (bootWord s)=true := by
  decide +revert +kernel

private theorem second (s : State) (b : Bool) :
    valid (secondPlan b s) b (bootSize s) (bootWord s) 11
      (word b (act b (act false s)))=true := by
  decide +revert +kernel

private theorem steady (s : State) (a b : Bool) :
    valid (steadyPlan a b s) b 11 (word a s) 11 (word b (act b s))=true := by
  decide +revert +kernel

private theorem transfer {n v m w : Nat} {plan : List Bool}
    (h : Held x (slot b y) s) (g : Has x 0 n v) (e : valid plan b n v m w=true) :
    Has (frame x 3) 0 m w := by
  rw [valid,Bool.and_eq_true,decide_eq_true_eq] at e
  have u := Stride.sound ((Front.packed h).append g) e.2
  rw [e.1] at u
  intro i l
  rw [u i l,frame]
  congr 1
  omega

theorem enter {z : Row} (h : Held x (slot false y) s)
    (g : Held (frame x 3) (slot b z) (act false s)) :
    Has (frame (frame x 3) 3) 0 11 (word b (act b (act false s))) :=
  transfer g (transfer h h.data (boot s)) (second s b)

theorem advance {a : Bool} (h : Held x (slot b y) s) (g : Has x 0 11 (word a s)) :
    Has (frame x 3) 0 11 (word b (act b s)) :=
  transfer h g (steady s a b)

end Rule30.Two.Reach.Monitor.Wide
