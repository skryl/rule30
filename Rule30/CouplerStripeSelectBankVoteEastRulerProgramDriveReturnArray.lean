import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnWrite

/-! A register at ordinal i only needs alignment through its
third data bit. The rest of the tape can be arbitrary. The
staggered dates grow strictly with i, independently of every
opcode and operand. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

attribute [local irreducible] cell tile link header

def tape (rs : List Order) := header ++ program rs
def position (i : Nat) : Int := -27-66*↑i
def stamp (m i : Nat) := date (29+66*i) m-6
def select (op c : Bool) (rs : List Order) := rs.foldl forward (selector op c)

def row (y : Row) (op c : Bool) (rs : List Order) :=
  init y op c (tape rs)

@[simp] theorem tapeLength (rs : List Order) : (tape rs).length=10+66*rs.length := by
  rw [tape,List.length_append,headerLength,width]

theorem cut (rs ss : List Order) (r : Order) :
    tape (rs++r::ss)=tape rs ++ (tile r.entry ++ (link r ++ program ss)) := by
  simp only [tape,join,program,record,List.append_assoc]

theorem finite (y : Row) (op c : Bool) (rs : List Order) :
    let x := row y op c rs
    (∀j : Int,j< -10-66*↑rs.length → x j=y j) ∧ (∀j : Int,16<j → x j=false) := by
  obtain ⟨g,h⟩ := outside y op c (tape rs)
  exact ⟨fun _ l => g _ (by rw [tapeLength];omega),h⟩

variable {x : Row} {op c : Bool} {rs ss : List Order} {r : Order} {t : Nat}

theorem trim (h : Installed x op c (tape (rs++r::ss))) :
    Installed x op c (tape rs ++ (tile r.entry).take 19) := by
  have g := h.payload
  rw [cut,←List.take_append_drop 19 (tile r.entry),List.append_assoc,
    ←List.append_assoc] at g
  exact ⟨h.controller,g.head⟩

theorem deliver (g : Fits x t 0 (tape rs)) (l : 6≤t)
    (e : history x 0 t 6=scan (List.replicate 6 blank) (bits 17 (panel op c))) :
    history x (0-↑(tape rs).length) t 6=port (select op c rs) := by
  rw [path g l,e,tape,append,release,steps]
  rfl

theorem widthAt (rs : List Order) (r : Order) :
    (tape rs ++ (tile r.entry).take 19).length=29+66*rs.length := by
  rw [List.length_append,tapeLength,List.length_take,tileLength]
  omega

theorem scheduled (h : Installed x op c (tape (rs++r::ss))) (m : Nat) :
    Visit x (stamp m rs.length) (position rs.length) (select op c rs) r := by
  let n := (tape rs ++ (tile r.entry).take 19).length
  have l : 6≤date n m := Nat.le_trans (by decide) (large n m)
  have v := matched (trim h) m
  have z := deliver v.head l (incoming (trim h) m 6 l)
  have b := h.payload
  rw [cut] at b
  have s := seen (r:=r) b.rest.head v.rest z l
  rw [show 0-↑(tape rs).length-17=position rs.length by rw [tapeLength,position];omega] at s
  have f : n=29+66*rs.length := widthAt _ _
  change Visit x (date (29+66*rs.length) m-6) _ _ _
  rw [←f]
  exact s

theorem read (y : Row) (op c : Bool) (rs ss : List Order) (r : Order) (m : Nat) :
    Visit (row y op c (rs++r::ss)) (stamp m rs.length) (position rs.length)
      (select op c rs) r :=
  scheduled (setup y op c _) m

theorem later (m i : Nat) : stamp m i+1<stamp m (i+1) := by
  let n := 29+66*i
  have h := large n m
  have z : date (29+66*(i+1)) m=date n m * 2^66 := by
    rw [show 29+66*(i+1)=n+66 by unfold n;omega,date,date,Nat.pow_add,
      ←Nat.mul_assoc,Nat.mul_right_comm]
  have g := Nat.mul_le_mul_left (date n m) (by decide : 2≤2^66)
  rw [stamp,stamp,z]
  unfold n at *
  omega

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
