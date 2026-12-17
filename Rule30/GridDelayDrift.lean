import Rule30.GridDelayGate

/-!
One periodic continuation updates the delay without a length bound.
The last generated parity determines the direction. There is no
terminal comparison stripe in this variant.
-/
namespace Rule30.Grid.DelayWord.Drift
open ForwardLoom ForwardLoom.Weave
open Ruler (frame)

def turn17 (b : Bool) : Script := if b then List.replicate 17 none else []
def load : Nat → Word → Script
  | _, [] => []
  | m, b::x => turn17 b++tests true m++load (2*m) x

def padding (n : Nat) := (34-limit n%34)%34
def prelude (x : Word) := tests true (padding x.length)++load 1 x
def count (n : Nat) := padding n+limit n
def width0 (x : Word) := 3885*count x.length+21114*x.count true
def ticks (x : Word) := 2969*count x.length+16218*x.count true
def direction (x : Word) := running false x

/-- The first turn supplies the control for twelve tests. The second
turn restores the bit. The control is generated inside the pulse. -/
def lap : Script := [none]++tests true 7++tests false 5++[none]
def route : Nat → Script
  | 0 => []
  | k+1 => route k++lap

theorem turn (b s : Bool) :
    value (turn17 b) s=carry s b ∧ score (turn17 b) s=0 ∧
    trials (turn17 b)=0 ∧ Scale.flips (turn17 b)=17*b.toNat := by
  cases b <;> cases s <;> decide

theorem loaded_word (x : Word) (m : Nat) (s : Bool) :
    value (load m x) s=running s x ∧ score (load m x) s=m*pack (digits s x) ∧
    trials (load m x)=m*limit x.length ∧ Scale.flips (load m x)=17*x.count true := by
  induction x generalizing s m with
  | nil => simp [load,score,value,pack,digits,trials,Scale.flips,limit,running]
  | cons b x ih =>
    obtain ⟨v,p,l,r⟩ := turn b s
    obtain ⟨a,d,e,f⟩ := sample true (carry s b) m
    rw [load,value_add,value_add,v,a,running,Balance.add,Balance.add,value_add,v,a,p,d,
      trials_add,trials_add,flips_add,flips_add,l,r,e,f]
    obtain ⟨u,w,t,h⟩ := ih (2*m) (carry s b)
    rw [u,w,t,h,digits,pack,List.length_cons,limit,List.count_cons]
    have k : points (some true) (carry s b)=(carry s b).toNat := by
      cases carry s b <;> rfl
    simp only [k,Nat.mul_add,Nat.mul_left_comm m 2,Nat.mul_assoc]
    cases b <;> simp <;> omega

theorem input (x : Word) :
    value (prelude x) false=direction x ∧ score (prelude x) false=number x ∧
    trials (prelude x)=count x.length ∧ Scale.flips (prelude x)=17*x.count true := by
  obtain ⟨v,p,l,r⟩ := loaded_word x 1 false
  obtain ⟨a,d,e,f⟩ := sample true false (padding x.length)
  simp only [prelude,value_add,a,v,Balance.add,d,p,trials_add,e,l,flips_add,f,r,points,
    Nat.one_mul,direction,count,number,Nat.zero_add]
  simp

theorem length_eq (w : Script) :
    width (program w)=3885*trials w+1242*Scale.flips w ∧
    offset (program w)=91*trials w+32*Scale.flips w ∧
    base w=2969*trials w+954*Scale.flips w := by
  induction w with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b w ih =>
    have f : width (command b)=3885*trials [b]+1242*Scale.flips [b] ∧
        offset (command b)=91*trials [b]+32*Scale.flips [b] ∧
        Weave.clock b=2969*trials [b]+954*Scale.flips [b] := by
      cases b with
      | none => decide
      | some b => cases b <;> decide
    rw [show program (b::w)=command b++program w from rfl,width_add,offset_add,base,
      show trials (b::w)=trials [b]+trials w from trials_add [b] w,
      show Scale.flips (b::w)=Scale.flips [b]+Scale.flips w from flips_add [b] w]
    exact ⟨by omega,by omega,by omega⟩

theorem dimensions (x : Word) :
    width (program (prelude x))=width0 x ∧
    offset (program (prelude x))%34=0 ∧ base (prelude x)=ticks x := by
  obtain ⟨_,_,t,f⟩ := input x
  have a := length_eq (prelude x)
  rw [t,f] at a
  have h : count x.length%34=0 := by unfold count padding; omega
  unfold width0 ticks
  exact ⟨by omega,by omega,by omega⟩

theorem cycle (s : Bool) :
    value lap s=s ∧ score lap s=(if s then 5 else 7) ∧
    width (program lap)=49104 ∧ offset (program lap)=1156 ∧ base lap=37536 := by
  cases s <;> decide

theorem path (s : Bool) (k : Nat) :
    value (route k) s=s ∧ score (route k) s=(if s then 5*k else 7*k) ∧
    width (program (route k))=49104*k ∧ offset (program (route k))=1156*k ∧
    base (route k)=37536*k := by
  have u (a b : Script) : base (a++b)=base a+base b := by
    induction a with
    | nil => simp [base]
    | cons b a ih => rw [List.cons_append,base,base,ih,Nat.add_assoc]
  induction k with
  | zero => cases s <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨a,b,c,d,e⟩ := cycle s
    rw [route,value_add,Balance.add,ih.1,a,b,u,
      show program (route k++lap)=program (route k)++program lap from List.flatMap_append,
      width_add,offset_add]
    cases s <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;>
      exact ⟨trivial,by omega,by omega,by omega,by omega⟩

theorem join {x : Row} {j : Int} {p : Nat} {as bs : List Block}
    (a : Cold x j p as) (b : Cold x (j-↑(width as)) (p+offset as) bs) :
    Cold x j p (as++bs) := by
  induction as generalizing j p with
  | nil => simpa [width,offset] using b
  | cons c as ih =>
    rw [Cold] at a
    rw [width,offset,←Nat.add_assoc,
      show j-↑(span c+width as)=j-↑(span c)-↑(width as) by omega] at b
    exact ⟨a.1,ih a.2 b⟩

def west (i : Int) := lower (program lap) 17 ((-1-i)%49104).toNat

def row (x : Word) : Row := fun i =>
  if i<0 then west i
  else place (fun _ => false) (width0 x) (program (prelude x)) i

theorem periodic (i : Int) : west (i-49104)=west i := by
  unfold west
  rw [show (-1-(i-49104))%49104=(-1-i)%49104 by omega]

theorem exterior (x : Word) (i : Int) :
    (i<0 → row x i=west i) ∧ (↑(width0 x)+957≤i → row x i=false) := by
  constructor
  · intro h;rw [row,if_pos h]
  intro h
  rw [row,if_neg (by omega),upper _ _ _ h]

theorem stripe (x : Word) (k : Nat) : Cold (row x) (-49104*↑k) 17 (program lap) := by
  let j : Int := -49104*↑k
  apply Scale.congruent (loaded (fun _ => false) j (program lap)).1
  intro i l u
  rw [(cycle false).2.2.1] at l
  rw [place,if_pos u,(exterior x i).1 (by unfold j at *;omega),west]
  congr 1
  have e : (-1-i)%49104=(j-1-i)%49104 := by unfold j;omega
  rw [e,Int.emod_eq_of_lt (by omega) (by omega)]

theorem repeated (x : Word) (k : Nat) : Cold (row x) 0 17 (program (route k)) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [route,show program (route k++lap)=program (route k)++program lap from
      List.flatMap_append]
    apply join ih
    obtain ⟨_,_,w,o,_⟩ := path false k
    rw [w,o,show (0:Int)-↑(49104*k:Nat)= -49104*↑k by omega]
    exact (stripe x k).adjust (by omega)

def visit (x : Word) (k : Nat) := prelude x++route k

theorem complete (x : Word) (k : Nat) :
    Loaded (row x) (width0 x) (program (visit x k)) := by
  have a := loaded (fun _ => false) (width0 x) (program (prelude x))
  obtain ⟨w,p,_⟩ := dimensions x
  constructor
  · rw [visit,show program (prelude x++route k)=program (prelude x)++program (route k) from
      List.flatMap_append]
    apply join
    · apply Scale.congruent a.1
      intro i l _
      rw [w] at l
      rw [row,if_neg (by omega)]
    rw [w,Int.sub_self]
    exact (repeated x k).adjust (by omega)
  intro i hi
  rw [row,if_neg (by omega)]
  exact a.2 i hi

end Rule30.Grid.DelayWord.Drift
