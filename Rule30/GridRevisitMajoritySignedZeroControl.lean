import Rule30.GridRevisitMajoritySignedZeroImage
import Rule30.Locality

/-!
The first emitted comparison selects an arithmetic mode for the
whole remaining register. Even changing just that generated bit
reverses one written digit at *every* later slot, and toggles a
separate write exactly when the second bit of the slot index is high.
The calculation itself uses the original unmodified orbit.
-/
namespace Rule30.Grid.Revisit.Majority.Signed.Zero.Mode
open RingScan (Tape)
open Layout (slots flag total)
open HiddenTile.Relay (put)
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option Elab.async false

structure Four (x : Row) (q : Int) (c h d : Bool) : Prop where
  control : x (q+2)=c
  low : x (q+1)=false
  high : x q=(!h)
  operand : x (q-1)=(!d)

def written (x : Row) (q : Int) := (step x q,step x (q+1))
def write (c h d : Bool) := (h ^^ d,(!h) ^^ c)
def startAt (p : List Op) (u : Input) (a v : Bool) (s : Tape) := atSlot p u a v s 0
def invert (x : Row) := put x 1 (!x 1)
def later (x : Row) (j : Nat) := written (run x (12*j)) (spot j)

variable {p : List Op} {u : Input} {a v : Bool} {s : Tape} {j : Nat}
    {x : Row} {q : Int} {c h d : Bool}

theorem Four.execute (e : Four x q c h d) : written x q=write c h d := by
  simp only [written,step,show q+1-1=q by omega,show q+1+1=q+2 by omega,
    e.control,e.low,e.high,e.operand]
  cases c <;> cases h <;> cases d <;> rfl

theorem here (e : Safe p u 0) (a v : Bool) (s : Tape) (l : j≤slots p u) :
    Four (atSlot p u a v s j) (spot j) (a ^^ answer p u j) (digit j)
      (data a (modified p a v) j) := by
  have g := issue e a v s l
  have f : ∀a b h d : Bool,
      (state a b h d).testBit 0=(a ^^ b) ∧ (state a b h d).testBit 1=false ∧
      (state a b h d).testBit 2=(!h) ∧ (state a b h d).testBit 3=(!d) := by decide +kernel
  obtain ⟨z,y,w,r⟩ := f a (answer p u j) (digit j) (data a (modified p a v) j)
  constructor
  · simpa only [Int.natCast_zero,Int.sub_zero] using (g 0 (by decide)).trans z
  · rw [←show spot j+2-↑(1:Nat)=spot j+1 by omega]
    exact (g 1 (by decide)).trans y
  · have t := (g 2 (by decide)).trans w
    rw [show spot j+2-↑(2:Nat)=spot j by omega] at t
    exact t
  rw [←show spot j+2-↑(3:Nat)=spot j-1 by omega]
  exact (g 3 (by decide)).trans r

theorem first (e : Safe p u 0) (a v : Bool) (s : Tape) :
    Four (startAt p u a v s) (-1) (a ^^ decide (0<total p u)) false (modified p a v) := by
  have z := here e a v s (Nat.zero_le _)
  rw [data,show digit (0/2)=false from rfl,Bool.and_false,Bool.xor_false] at z
  exact z

theorem operation (e : Safe p u 0) (a v : Bool) (s : Tape) (l : j≤slots p u) :
    later (startAt p u a v s) j=write (a ^^ answer p u j) (digit j) (data a (modified p a v) j) := by
  have z := (here e a v s l).execute
  rw [atSlot,turnTime,run_add] at z
  exact z

theorem changed (e : Safe p u 0) (a v : Bool) (s : Tape) (i : Int) (l : -2≤i) :
    invert (startAt p u a v s) i=startAt p u (!a) (v ^^ digit p.length) s i := by
  have g := first e a v s
  have z := first e (!a) (v ^^ digit p.length) s
  have Q : modified p (!a) (v ^^ digit p.length)=modified p a v := by
    exact (by decide : ∀a v d : Bool,(v ^^ d ^^ ((!a) && d))=(v ^^ (a && d))) _ _ _
  rw [Q] at z
  have cases : i=1 ∨ i=0 ∨ i= -1 ∨ i= -2 ∨ 1<i := by omega
  rcases cases with rfl|rfl|rfl|rfl|m
  · have g₁ : startAt p u a v s 1=_ := g.control
    have z₁ : startAt p u (!a) (v ^^ digit p.length) s 1=_ := z.control
    rw [invert,put,if_pos rfl,g₁,z₁]
    exact (by decide : ∀a b : Bool,(!(a ^^ b))=((!a) ^^ b)) _ _
  · exact g.low.trans z.low.symm
  · exact g.high.trans z.high.symm
  · exact g.operand.trans z.operand.symm
  rw [invert,put,if_neg (by omega),startAt,startAt,atSlot,atSlot]
  apply light_cone
  intro k h _
  unfold turnTime at h
  rw [front _ _ _ _ _ _ (by omega),front _ _ _ _ _ _ (by omega)]

theorem influence (e : Safe p u 0) (a v : Bool) (s : Tape) (l : j≤slots p u) :
    let x := startAt p u a v s
    later (invert x) j=((later x j).1 ^^ digit (j/2),!(later x j).2) := by
  have q : later (invert (startAt p u a v s)) j=later (startAt p u (!a) (v ^^ digit p.length) s) j := by
    have y (i : Int) (w : spot j-1≤i) :
        run (invert (startAt p u a v s)) (12*j) i=run (startAt p u (!a) (v ^^ digit p.length) s) (12*j) i :=
      light_cone fun k h _=>changed e _ _ _ _ (by unfold spot at w;omega)
    simp (disch := omega) only [later,written,step,y]
  dsimp only
  rw [q,operation e _ _ _ l,operation e _ _ _ l]
  exact (by decide : ∀a v m h b k : Bool,
    write ((!a) ^^ b) h (v ^^ m ^^ ((!a) && m) ^^ ((!a) && k))=
      ((write (a ^^ b) h (v ^^ (a && m) ^^ (a && k))).1 ^^ k,
       !(write (a ^^ b) h (v ^^ (a && m) ^^ (a && k))).2)) _ _ _ _ _ _

end Rule30.Grid.Revisit.Majority.Signed.Zero.Mode
