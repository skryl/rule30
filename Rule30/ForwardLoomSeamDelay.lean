import Rule30.ForwardLoomSeamLive

/-! The number of earlier high contacts at which a single
intervention suppresses the mark has no finite bound. Every extra
wait contains a pair of real 00 packets. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

def zeros (d : Nat) := List.replicate (2*d) false
def streak (k d : Nat) := lead k++zeros d
def laterInput (k d l : Nat) :=
  streak k d++false::true::List.replicate l true
def revised (k j d l : Nat) :=
  streak k j++true::(zeros (d-j)++true::List.replicate l true)
def contact (k j : Nat) := 20*k+40*j+25
def finalTick (k d : Nat) := 20*k+40*d+60
def order (k d l : Nat) := 8*k+12*d+4*l+21

theorem block (a b : Nat) : zeros (a+b)=zeros a++zeros b := by
  have a (i j : Nat) : List.replicate (i+j) false=
      List.replicate i false++List.replicate j false := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]
  rw [zeros,zeros,zeros,Nat.mul_add,a]

theorem Prefix.waiting {u : Word} {q : Bool} {n : Nat}
    (h : Prefix u q n) (d : Nat) : Prefix (u++zeros d) q n := by
  induction d with
  | zero => simpa [zeros]
  | succ d ih =>
    have a : Prefix ((u++zeros d)++[false]) (!q) n := ih.snoc (b:=false) rfl
    have b := a.snoc (b:=false) rfl
    rw [block,←List.append_assoc]
    rw [List.append_assoc] at b
    simpa only [turn,if_neg (by decide : ¬false=true),Bool.not_not] using b

theorem Prefix.ones {u : Word} {n : Nat}
    (h : Prefix u true n) (l : Nat) :
    Prefix (u++List.replicate l true) true (n+l) := by
  induction l with
  | zero => simpa
  | succ l ih =>
    rw [List.replicate_succ',←List.append_assoc,←Nat.add_assoc]
    exact ih.snoc (b:=true) rfl

theorem arrives (k d : Nat) : Prefix (streak k d) true k :=
  (entered k).waiting d

theorem low_phase (k d : Nat) :
    Prefix (streak k d++[false]) false k :=
  (arrives k d).snoc (b:=false) rfl

theorem streak_length (k d : Nat) : (streak k d).length=k+2*d+1 := by
  simp [streak,lead,zeros]

theorem lengths (k j d l : Nat) (h : j≤d) :
    (laterInput k d l).length=k+2*d+l+3 ∧ (revised k j d l).length=k+2*d+l+3 := by
  simp [laterInput,revised,streak_length,zeros];omega

end Rule30.ForwardLoom.Seam
