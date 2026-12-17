import Rule30.GridDelayBank
import Rule30.GridDelayListener

/-!
An indefinitely running counter with a comparison encoded in its
initial delay. The two input fields contain independent literal
words. The width and the translation depend only on their length.
-/
namespace Rule30.Grid.DelayWord.Order
open ForwardLoom ForwardLoom.Weave
open Ruler (frame)
open Drift (lap route west)

def units (n : Nat) := max 1 (limit n)
def gap (n : Nat) : Nat := if n≤1 then 0 else 2^(12*(n-1))
def distance (n : Nat) := gap n+units n
def size (n : Nat) := 49104*units n
def firstSlot (n : Nat) := 1111*gap n+6*units n
def lastSlot (n : Nat) := firstSlot n+units n

def code (x u : Word) :=
  let n := x.length
  let m := units n
  write true 1 x ++ Bank.pairs (m-n) ++ tests false (m-limit n) ++
    tests true (11*m-limit n) ++ ask 1 u

def score0 (x u : Word) := score (code x u) false

theorem sum (x u : Word) (h : x.length=u.length) :
    score0 x u+pack u=units x.length+number x ∧
    trials (code x u)=12*units x.length ∧ Scale.flips (code x u)=2*units x.length := by
  let n := x.length
  let m := units n
  obtain ⟨a,b,c,d⟩ := Bank.gap (m-n) false
  obtain ⟨v,p,t,f⟩ := sample false false (m-limit n)
  obtain ⟨w,q,r,s⟩ := sample true false (11*m-limit n)
  obtain ⟨l,j⟩ := geometry true 1 x
  obtain ⟨e,i,z⟩ := request 1 u
  rw [←h,Nat.one_mul,Nat.one_mul] at e
  rw [←h,Nat.one_mul] at i
  have big : limit n≤m := Nat.le_max_right _ _
  have enough := large n
  change score0 x u+pack u=m+number x ∧ _=12*m ∧ _=2*m
  unfold m n at *
  simp only [score0,code,trials_add,flips_add,Balance.add,value_add,restore,tally,
    if_true,Nat.one_mul,a,b,c,d,v,p,t,f,w,q,r,s,l,j,i,z,number,
    show points (some false) false=1 from rfl,show points (some true) false=0 from rfl,
    Nat.mul_zero,Nat.mul_one]
  omega

theorem finite_size (x u : Word) (h : x.length=u.length) :
    width (program (code x u))=size x.length ∧
    offset (program (code x u))=1156*units x.length ∧ base (code x u)=37536*units x.length := by
  obtain ⟨_,a,b⟩ := sum x u h
  have z := Drift.length_eq (code x u)
  rw [a,b] at z
  unfold size
  omega

def native (x u : Word) : Row := fun i =>
  if i<0 then west i
  else place (fun _ => false) (size x.length) (program (code x u)) i

/-- The shift is by whole periods. Only the word length enters it. -/
def move (n : Nat) : Int := 49104*↑(distance n)
def row (x u : Word) := atCut (native x u) (move x.length)

theorem native_blank (x u : Word) (i : Int) (h : ↑(size x.length)+957≤i) :
    native x u i=false := by
  rw [native,if_neg (by omega),upper _ _ _ h]

theorem common (x u : Word) (i : Int) :
    (i< -move x.length → row x u i=west i) ∧
    (957-49104*↑(gap x.length)≤i → row x u i=false) := by
  constructor
  · intro h
    rw [row,atCut,native,if_pos (by omega)]
    unfold move west
    rw [show (-1-(49104*(distance x.length:Int)+i))%49104=(-1-i)%49104 by omega]
  intro h
  apply native_blank
  unfold size move distance
  omega

theorem dry (x u : Word) (t : Nat) (r : Int) (h : 957-49104*↑(gap x.length)≤r) :
    frame (row x u) t r=false := by
  have a : ∀ i≥r,row x u i=(fun _ => false : Row) i := fun i l =>
    (common x u i).2 (by omega)
  rw [Ruler.same a t _ (Int.le_refl _)]
  unfold frame
  suffices b : ∀ i,run (fun _ => false) t i=false from b _
  induction t with
  | zero => exact fun i => rfl
  | succ t ih =>
    intro i
    rw [run,step,ih,ih,ih]
    rfl

def stage (x u : Word) (k : Nat) := code x u++route k

theorem complete (x u : Word) (h : x.length=u.length) (k : Nat) :
    Loaded (native x u) (size x.length) (program (stage x u k)) := by
  obtain ⟨w,p,_⟩ := finite_size x u h
  have a := loaded (fun _ => false) (size x.length) (program (code x u))
  constructor
  · rw [stage,show program (code x u++route k)=program (code x u)++program (route k) from
      List.flatMap_append]
    apply Drift.join
    · apply Scale.congruent a.1
      intro i l _
      rw [w] at l
      rw [native,if_neg (by omega)]
    rw [w,Int.sub_self,p]
    apply Cold.adjust (p:=17) _ (by omega)
    apply Scale.congruent (Drift.repeated [] k)
    intro i _ l
    rw [(Drift.exterior [] i).1 l,native,if_pos l]
  intro i hi
  rw [native,if_neg (by omega)]
  exact a.2 i hi

def eta (x u : Word) (k : Nat) :=
  699+37536*units x.length+34*score0 x u+37774*k

private theorem plus (a b : Script) : base (a++b)=base a+base b := by
  induction a with
  | nil => simp [base]
  | cons c a ih => rw [List.cons_append,base,base,ih,Nat.add_assoc]

theorem flips_parity (a : Script) (c : Bool) :
    value a c=(if Scale.flips a%2=0 then c else !c) := by
  induction a generalizing c with
  | nil => rfl
  | cons d a ih =>
    cases d with
    | none =>
      rw [value,update,ih,Scale.flips]
      split <;> split <;> simp <;> omega
    | some d => rw [value,update,ih,Scale.flips]

theorem time (x u : Word) (h : x.length=u.length) (k : Nat) :
    ↑(size x.length)-↑(width (program (stage x u k)))=Drift.ray k ∧
    offset (program (stage x u k))%34=0 ∧
    duration (program (stage x u k)) false=eta x u k := by
  obtain ⟨w,p,b⟩ := finite_size x u h
  obtain ⟨_,s,r,z,t⟩ := Drift.path false k
  have e : base (stage x u k)=base (code x u)+base (route k) := plus _ _
  have m := (sum x u h).2.2
  have y : value (code x u) false=false := by
    rw [flips_parity,m,if_pos (by omega)]
  have l : value (stage x u k) false=false := by
    rw [stage,value_add,y,(Drift.path false k).1]
  rw [(Weave.read ..).2,l,e,b,t,stage,Balance.add,y,s,
    show program (code x u++route k)=program (code x u)++program (route k) from List.flatMap_append,
    width_add,offset_add,w,p,r,z,show wait false=699 from rfl,if_neg (by decide)]
  unfold Drift.ray eta score0
  omega

end Rule30.Grid.DelayWord.Order
