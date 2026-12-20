import Rule30.GridRevisitPhaseDelay

/-!
A generated delay on one ordinary row. Two independently supplied
Boolean vectors determine an unbounded dot product in flight. The
resulting pulse enters the same western control for all inputs.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay
open HiddenFollow.Phase
open Unary (Ahead)
open Ruler (frame)

abbrev Data := List (Bool × Bool)

def packet (a b : Bool) : Data :=
  List.replicate 73 (a,b) ++ List.replicate 13 (true,true) ++ List.replicate 33 (false,false)
def records : Data → Data
  | [] => []
  | (a,b)::u => packet a b ++ records u
def count (u : Data) := 208*u.length-dot u
def width (u : Data) := 5736*(records u).length
def index (i : Int) := (-1195-i).toNat/4983
def offset (i : Int) := (-1195-i).toNat%4983
def station : Row := fun i =>
  if i< -1194 then Unary.cell (loop (index i)) (31+32*index i) (offset i)
  else if i<0 then (body true 18).testBit (i+1194).toNat else false
def row (u : Data) := load station (width u) (records u)

theorem append (u v : Data) : dot (u++v)=dot u+dot v := by
  induction u with
  | nil => simp [dot]
  | cons a u ih => rw [List.cons_append,dot,dot,ih,Nat.add_assoc]

theorem one : ∀a b,(packet a b).length=119 ∧ dot (packet a b)=13+73*(a && b).toNat := by
  decide +kernel

theorem arithmetic (u : Data) :
    (records u).length=119*u.length ∧ dot (records u)=13*u.length+73*dot u ∧ dot u≤u.length := by
  induction u with
  | nil => decide
  | cons z u ih =>
    obtain ⟨a,b⟩ := z
    rw [records,List.length_append,List.length_cons,append,(one a b).1,(one a b).2,dot]
    have l : (a && b).toNat≤1 := by cases a <;> cases b <;> decide
    omega

theorem west (u : Data) (i : Int) (l : i<0) : row u i=station i := by
  exact HiddenFollow.Phase.west _ _ _ _ (by unfold width;omega)

theorem east (u : Data) (i : Int) (l : ↑(width u)+20≤i) : row u i=false := by
  rw [row,HiddenFollow.Phase.east _ _ _ _ l,station,if_neg (by omega),if_neg (by omega)]

theorem fixed (i : Int) (l : i< -1194) : station (i-169422)=station i := by
  have a : index (i-169422)=index i+34 := by unfold index;omega
  have b : offset (i-169422)=offset i := by unfold offset;omega
  rw [station,station,if_pos (by omega),if_pos l,a,b,
    show loop (index i+34)=loop (index i) by rw [loop,loop,show (index i+34)%2=index i%2 by omega],
    Unary.cell,Unary.cell,Unary.body,Unary.body,body,body,
    show (31+32*(index i+34))%34=(31+32*index i)%34 by omega,
    show (31+32*(index i+34)+19)%34=(31+32*index i+19)%34 by omega]

theorem ahead (u : Data) : Ahead (row u) 0 18 loop := by
  constructor
  · intro i l
    rw [west _ _ (by omega),station,if_neg (by omega),if_pos (by omega),
      show ((0:Int)-1194+↑i+1194).toNat=i by omega]
  intro n
  constructor
  · intro i l
    let k : Int := 0-1194-4983*↑n-3789+↑i
    have e : index k=n := by unfold index k;omega
    have r : offset k=3788-i := by unfold offset k;omega
    rw [west _ _ (by omega),station,if_pos (by omega),e,r,Unary.cell,if_pos (by omega),
      show 3788-(3788-i)=i by omega]
  intro i l
  let k : Int := 0-1194-4983*↑n-3789-1194+↑i
  have e : index k=n := by unfold index k;omega
  have r : offset k=4982-i := by unfold offset k;omega
  rw [west _ _ (by omega),station,if_pos (by omega),e,r,Unary.cell,if_neg (by omega),
    show 4982-(4982-i)=i by omega]

theorem loaded (u : Data) : In (row u) 0 (count u) := by
  obtain ⟨n,d,l⟩ := arithmetic u
  obtain ⟨t,h,a,b⟩ := (HiddenFollow.Phase.loaded station (width u) (records u)).product
  rw [show t=2482*count u by unfold count;omega,
    show (↑(width u):Int)-5736*↑(records u).length=0 by unfold width;omega] at a b
  refine ⟨ahead u,fun k m => (a k m).rephase ?_,b,?_⟩
  · rw [n,show 18+78*(119*u.length)+k=(18+k)+34*(273*u.length) by omega,
      Nat.add_mul_mod_self_left]
  rw [show State.low.phase=18 by rfl,show 2482*count u=34*(73*count u) by omega,
    Nat.add_mul_mod_self_left]

theorem answer (u : Data) : bit (count u)=decide (dot u%2=0) := by
  have h := (arithmetic u).2.2
  unfold bit count
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem product (u : Data) :
    let x := row u
    let t := time (count u)
    run x t (-175)=decide (dot u%2=0) ∧
    ∀n,run x (t+7484*n) (-175-2482*↑n)=(decide (dot u%2=0) ^^ !bit n) := by
  rw [←answer]
  exact ⟨(loaded u).raw,(loaded u).later⟩

end Rule30.Grid.Revisit.PhaseCounter.Delay
