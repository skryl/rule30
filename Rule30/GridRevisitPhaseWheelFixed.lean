import Rule30.GridRevisitPhaseWheelSync

/-!
The same period-40596 western stock and zero eastern tail work for
all four states and every finite program. The two-bit result runs
forever in the fixed terminal circuit. Neither tail depends on the
program length or on the operation choices.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel.Hold
open HiddenFollow.Phase (body)
open HiddenFollow.Phase.Tap (background periodic)
open Ruler (frame)

theorem aligned (n : Nat) (r : Int) (l : r< -3582*↑n) :
    idle (-(935*↑n)) 30 (r+↑(2647*n:Nat))=idle 0 (30+2647*n) r := by
  rw [idle,idle,if_pos (by omega),if_pos (by omega),background,background,body,body]
  let k := (-(935*(n:Int))-1-(r+↑(2647*n:Nat))).toNat
  have u : ((0:Int)-1-r).toNat=k+3582*n := by unfold k;omega
  rw [u,show (k+3582*n)/1194=k/1194+3*n by omega,
    show 30+2647*n+13*(k/1194+3*n)=(30+13*(k/1194))+34*(79*n) by omega,
    Nat.add_mul_mod_self_left,show (k+3582*n)%1194=k%1194 by omega]

theorem common (i : Fin 4) (v : List Op) (r : Int) (l : r< -530335*↑v.length) :
    row i v r=idle 0 30 r := by
  have a (s : Int) (u : s< -199*↑(18*v.length:Nat)) :
      frame (row i v) (2647*v.length) s=idle 0 (30+2647*v.length) s := by
    rw [frame,(entered i v).2 _ (by omega),aligned _ _ (by omega)]
  exact undoAll a _ (by omega)

def margin (v : List Op) := 40596*(14*v.length)

def encode (i : Fin 4) : List Bool := [i.val.testBit 1,i.val.testBit 0]
def decode (w : List Bool) : Fin 4 :=
  ⟨2*(w.headD false).toNat+(w.tail.headD false).toNat,by
    cases w.headD false <;> cases w.tail.headD false <;> decide⟩
def write : List Op → List Bool
  | [] => []
  | .increment::v => false::write v
  | .rotate::v => true::false::write v
  | .merge::v => true::true::write v
def read : List Bool → List Op
  | [] | [true] => []
  | false::v => .increment::read v
  | true::false::v => .rotate::read v
  | true::true::v => .merge::read v

theorem parse (v : List Op) : read (write v)=v := by
  induction v with
  | nil => rfl
  | cons x v ih => cases x <;> rw [write,read,ih]

def code : Encoding where
  left := ⟨List.ofFn fun i : Fin 40596 => background 30 i.val,
    by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start w := -↑(margin (read (w.drop 2)))
  data w :=
    let v := read (w.drop 2)
    List.ofFn fun i : Fin (margin v+122) => row (decode w) v (-↑(margin v)+↑i.val)

theorem phases (p n r : Nat) : background p (r+40596*n)=background p r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show r+40596*(n+1)=r+40596*n+40596 by omega,periodic,ih]

theorem exact_row (w : List Bool) :
    code.row w=row (decode w) (read (w.drop 2)) := by
  funext i
  let v := read (w.drop 2)
  let a := margin v
  rw [Encoding.row]
  simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  by_cases l : i< -↑a
  · rw [if_pos l,common _ _ _ (by unfold a margin v at l;omega),idle,if_pos (by omega)]
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    have p : ∀k, background 30 (k%40596)=background 30 k := by
      intro k
      conv => rhs; rw [show k=k%40596+40596*(k/40596) by omega]
      rw [phases]
    rw [p,show ((0:Int)-1-i).toNat=(-↑a-i-1).toNat+40596*(14*v.length) by
      unfold a margin at *;omega,phases]
  rw [if_neg l]
  split
  · rw [show -(↑(margin (read (w.drop 2))):Int)+↑(i- -↑(margin (read (w.drop 2)))).toNat=i by
      have u : i≥ -↑a := by omega
      unfold a v at u
      omega]
  rename_i h
  rw [row,silent _ _ _ _ (by unfold a v at *;omega)]
  simp only [Period.read,List.length_cons,List.length_nil,Nat.zero_add,Nat.mod_one]
  rfl

theorem encoded (i : Fin 4) (v : List Op) (k : Nat) :
    Held (run (code.row (encode i++write v)) (2647*v.length+1776*k))
      (-(935*↑v.length)-612*↑k) (execute v i) := by
  have h : decode (encode i++write v)=i :=
    (by decide : ∀i,decode (encode i)=i) i
  rw [exact_row,h,show (encode i++write v).drop 2=write v by rfl,parse]
  exact infinite i v k

end Rule30.Grid.Revisit.PhaseCounter.Wheel.Hold
