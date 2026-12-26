import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnFast
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramResult

/-! The addressed panel and the 32-site Ruler fixture
occupy a single compact patch on a blank background. Every
physical Ruler return therefore includes all the records. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Cycle)
attribute [local irreducible] cell tile link header Switch.Register.right

def offset (rs : List Order) : Int := 42+66*↑rs.length
def size (rs : List Order) := 25+66*rs.length
def shift (x : Row) (b : Int) : Row := fun j => x (j-b)

def unitRow (op c : Bool) (rs : List Order) :=
  row (fun i => Depth.base true (i+offset rs)) op c rs

def board (op c : Bool) (rs : List Order) :=
  shift (unitRow op c rs) (offset rs)

theorem moved (x : Row) (b i : Int) (t : Nat) :
    right (shift x b) t (i+b)=right x t i := by
  induction t generalizing i with
  | zero => simp [shift]
  | succ t ih =>
    rw [Switch.Register.advance,Switch.Register.advance,ih,
      show i+b+1=i+1+b by omega,show i+b+2=i+2+b by omega,ih,ih]

theorem mounted (op c : Bool) (rs : List Order) :
    Layout (board op c rs) (size rs) := by
  have p := finite (fun i => Depth.base true (i+offset rs)) op c rs
  have q := pins op false false c
  have u : (↑(high (size rs)):Int)-offset rs=16 := by unfold high size offset;omega
  have v : Program.start (size rs)+1-offset rs=15 := by
    unfold Program.start size offset;omega
  refine ⟨⟨?_,by unfold high size;omega,?_,?_⟩,?_⟩
  · intro i l
    rw [board,shift,unitRow,p.1 _ (by unfold offset;omega),Int.sub_add_cancel]
  · rw [board,shift,u,unitRow,row,init,if_pos (by decide)]
    exact q.2.1
  · intro i l
    exact p.2 _ (by omega)
  rw [board,shift,v,unitRow,row,init,if_pos (by decide)]
  exact q.2.2.1

theorem mountSize (op c : Bool) (rs : List Order) :
    let x := board op c rs
    (∀i : Int,i<0 → x i=false) ∧ (∀i : Int,58+66*↑rs.length<i → x i=false) := by
  have p := (mounted op c rs).seed
  exact ⟨East.blank p,fun _ l => p.east _ (by unfold high size;omega)⟩

variable {op c : Bool} {rs ss : List Order} {r : Order} {s t : Nat}

theorem atClock (h : Clock (board op c (rs++r::ss)) s) (k : Nat) (e : 0<k) :
    Visit (unitRow op c (rs++r::ss)) (s*k-6) (position rs.length)
      (select op c rs) r := by
  have l : 6≤s*k := by
    have f := h.1
    have g := h.2.1
    have v := Nat.le_mul_of_pos_right s e
    omega
  apply atReturn (setup _ op c _) l
  intro i b
  rw [←moved _ (offset (rs++r::ss))]
  have d : -14≤i+offset (rs++r::ss) := by
    simp only [offset,position,List.length_append,List.length_cons] at *
    omega
  have y := h.2.2.times k (i+offset (rs++r::ss)) d
  rw [board,shift,Int.add_sub_cancel] at y
  exact y

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
