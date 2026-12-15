import Rule30.ForwardLoomGridTape

/-! Execute the active prefix and identify the residual six runs.
The prefix adds a variable population of V tokens. -/
namespace Rule30.ForwardLoom.Grid
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state live plus)
open Spark.Source (group tape join cfg program atStep Stops)
open Cadence (pad)

def model (n i j : Nat) := field (3*i+1) (3*j+1) (3*n+4)
def bands (n i j : Nat) : Runs :=
  let a : Int := 16*↑(scale n)
  let b : Int := 2*↑(scale i)
  let c : Int := 2*↑(scale j)
  ⟨0,a-b+c,a-2*c,2*a+2*c,a+c,a+2*b-2*c,a+b⟩
def tail (n i j : Nat) := lead n i++(core n j++endRun n i)

variable (n : Nat) {i j : Nat}

theorem power (r : Nat) : (2:Int)^(3*n+r)=(scale n:Int)*2^r := by
  rw [addPower,scale,Int.natCast_pow];rfl

theorem shape (i j : Nat) : model n i j=bands n i j := by
  simp only [model,field,Runs.empty,left,right,large,Runs.layer,power,show (2:Int)^1=2 from rfl,
    show (2:Int)^4=16 from rfl,bands]
  congr 1 <;> omega

theorem valid (h : i≤n) (l : j≤n) : (model n i j).ok := by
  have := le n h;have := le n l;rw [shape];simp only [bands,Runs.ok];omega

theorem sum (i j : Nat) : (model n i j).sum=112*(scale n:Int)+4*(scale i:Int) := by
  rw [shape];simp only [bands,Runs.sum];omega

private theorem cat {a b c d : List Bool} (p : a=b) (q : c=d) :
    a++c=b++d := by rw [p,q]

theorem payload (h : i≤n) (l : j≤n) :
    cfg 0 (tail n i j++group false (occur n i))=(model n i j).row := by
  have := le n h;have := le n l
  rw [shape]
  simp only [tail,lead,core,center,endRun,List.append_assoc]
  rw [←join false]
  have link (x y : Nat) (w : List Bool) : group true x++(group true y++w)=
      group true (x+y)++w := by rw [join true x y,List.append_assoc]
  rw [link,link]
  simp only [bands,Runs.row,occur]
  apply congrArg (cfg 0)
  repeat' apply cat
  all_goals apply congrArg (group _)
  all_goals omega

theorem loaded (h : i≤n) (l : j≤n) :
    state program (input n i j) (base n i)=(model n i j).row := by
  rw [input,batch,edge,List.append_assoc]
  change atStep (cfg 0 (pad (flags n i)++tail n i j)) (base n i)=_
  rw [base,←blocks n h,Cadence.pass,written,payload n h l]

theorem rest (h : i≤n) (l : j≤n) (d : Nat) :
    state program (input n i j) (base n i+d)=atStep (model n i j).row d := by
  rw [state,plus]
  exact congrArg (fun x => iterateSource CTS.next x d) (loaded n h l)

theorem prior (h : i≤n) (l : j≤n) : live program (input n i j) (base n i) := by
  intro d u
  apply Spark.Source.before
  change d<(input n i j).length
  rw [lengthIn n h l];unfold base count at u;unfold size;omega

theorem permanent (h : i≤n) (l : j≤n) (a : j≠i) (d : Nat) :
    ¬CTS.halted (state program (input n i j) d) := by
  by_cases q : d<base n i
  · exact prior n h l d q
  rw [show d=base n i+(d-base n i) by omega,rest n h l]
  exact unequal (by omega) (by omega) (by omega) (valid n h l) _

theorem first (h : i≤n) : Stops (CTS.initial program (matched n i)) (index n i) := by
  have w : (model n i i).drains (-12) := drain (by omega) (valid n h h)
  have f : index n i=base n i+(4*(model n i i).sum+-12).toNat := by
    have := le n h;have := pos n
    rw [sum];unfold base count index;omega
  rw [f]
  constructor
  · change CTS.halted (state program (input n i i) (base n i+_))
    rw [rest n h h]
    exact w.2.1
  intro d u
  by_cases q : d<base n i
  · exact prior n h h d q
  change ¬CTS.halted (state program (input n i i) d)
  rw [show d=base n i+(d-base n i) by omega,rest n h h]
  exact w.2.2 _ (by omega)

theorem earlier (h : i≤n) (l : j≤n) :
    live program (input n i j) (index n i) := by
  by_cases a : j=i
  · subst j;exact (first n h).2
  exact fun d _ => permanent n h l a d

theorem classification (h : i≤n) (l : j≤n) :
    Spark.Source.stops (input n i j) ↔ j=i := by
  by_cases a : j=i
  · subst j;exact iff_of_true ⟨_,(first n h).1⟩ rfl
  exact iff_of_false (fun ⟨d,g⟩ => permanent n h l a d g) a

end Rule30.ForwardLoom.Grid
