import Rule30.DoubleRelayReelStationRewrite

/-! A comparison history can replace the entire tape at the live
port, without changing the program or its phase. Five of the six
directed replacements admit a single-site comparison. -/
namespace Rule30.DoubleRelay.Reel.Station.Rewrite
open Rule30.Packet (Has)
open Plan.Packed (join)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def write (q : Nat) (z : Row) : Row := fun j =>
  if -69≤j ∧ j≤ -67 then q.testBit (j+69).toNat else z j

/-- Canonical payload or a shortest replacement with the same
terminated word. Any cells after the first one are padding. -/
def payload (s d : Form) (short : Bool) : Nat :=
  match s,d,short with
  | .one,.two,true => 2
  | .two,.one,true => 7
  | .three,.one,true => 5
  | _,_,_ => d.byte

def edit (s d : Form) (short : Bool) (x : Row) :=
  write (payload s d short) (run x 154)

def splice (z q : Nat) := join 1 21 z (join 1 3 q (z >>> 24))
def band (s d : Form) (short : Bool) := splice s.strip (payload s d short)
def place (s d : Form) : Int := if s=.one ∨ d=.one then -69 else -68

variable {x y : Row} {h : Bool} {s d : Form}

theorem outside (q : Nat) (z : Row) (j : Int) (l : j< -69 ∨ -67<j) :
    write q z j=z j := if_neg (by omega)

theorem written (s d : Form) (short : Bool) (x : Row) :
    decode (edit s d short x)=d.word := by
  simp only [edit,decode,write]
  cases s <;> cases d <;> cases short <;> rfl

theorem unchanged (g : Prepared x y s.pair true h) (short : Bool) :
    edit s s short x=run x 154 := by
  have q : payload s s short=s.byte := by cases s <;> cases short <;> rfl
  funext j
  rw [edit,q,write]
  split
  · have z := cells g (j+69).toNat (by omega)
    rwa [show (-69:Int)+(↑(j+69).toNat:Int)=j by omega] at z
  rfl

theorem only (g : Prepared x y s.pair true h) (d : Form) (short : Bool) (j : Int) :
    edit s d short x j≠run x 154 j ↔
    -69≤j ∧ j≤ -67 ∧ (payload s d short).testBit (j+69).toNat≠s.byte.testBit (j+69).toNat := by
  rw [edit,write]
  split
  · have z := cells g (j+69).toNat (by omega)
    rw [show (-69:Int)+(↑(j+69).toNat:Int)=j by omega] at z
    simp_all
  simp
  omega

theorem single (g : Prepared x y s.pair true h) (neq : s≠d) (l : s≠.one ∨ d≠.three) (j : Int) :
    edit s d true x j≠run x 154 j ↔ j=place s d := by
  rw [only g]
  by_cases u : -69≤j ∧ j≤ -67
  · rcases (show j= -69 ∨ j= -68 ∨ j= -67 by omega) with rfl|rfl|rfl <;>
      clear g u <;> cases s <;> cases d <;> first | contradiction | revert l;decide
  have w : place s d= -69 ∨ place s d= -68 := by unfold place;split <;> simp
  omega

theorem changed (d : Form) (short : Bool) (g : Prepared x y s.pair true h) :
    Has (edit s d short x) (-90) s.size (band s d short) := by
  have z := raw g
  have l : 24≤s.size := by cases s <;> decide
  have left : Has (edit s d short x) (-90) 21 s.strip := by
    intro j u
    rw [edit,outside _ _ _ (by omega),z j (by omega)]
  have mid : Has (edit s d short x) (-69) 3 (payload s d short) := by
    intro j u
    rw [edit,write,if_pos (by omega),show ((-69:Int)+j+69).toNat=j by omega]
  have right : Has (edit s d short x) (-66) (s.size-24) (s.strip >>> 24) := by
    intro j u
    rw [Nat.testBit_shiftRight,z _ (by omega),edit,outside _ _ _ (by omega)]
    congr 1
    omega
  have q := left.append (mid.append right)
  rw [show 21+(3+(s.size-24))=s.size by omega] at q
  exact q

end Rule30.DoubleRelay.Reel.Station.Rewrite
