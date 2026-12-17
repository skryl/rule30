import Rule30.BobbinTallyInputFlow

/-! The relay contains one packet for each test and one spare.
The carry and tested cells can all be edited independently, and
the next displacement is exactly the new total. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Tally
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
set_option Elab.async false


def span (n : Nat) := (list n).length+1
def packets (n : Nat) : Tape := List.replicate (span n) 1
def pins (r n : Nat) := loc r 0 0::sites r (1+n) (list n)
def relay (r n : Nat) (u : Word) := u++layer (packets n) (3*r+1)
def answer (n m : Nat) (c : Bool) := c::votes m (list n)
def bias (r n : Nat) := offset r (1+n)+offset r (span n)+span n

theorem shape (r d : Nat) : layer (List.replicate d 1) (3*r+1)=row r d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ,layerCons,(middle r).1,ih]
    rfl

theorem sent (r d : Nat) :
    (layer (List.replicate d 1) (3*r+2)).length=5*(offset r d+d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ,layerCons,List.length_append,slotWidth,ih,offsetNext,
      show (1:Digit).val=1 from rfl]
    omega

variable {u z : Word} {r n m : Nat} {c : Bool}

theorem pinsClean (h : span n≤r) : clean (pins r n) := by
  have := long n
  exact lower (by unfold span at h;omega)

theorem names (n m : Nat) (c : Bool) : (answer n m c).length=span n := by
  rw [answer,List.length_cons,sizeVotes]
  rfl

theorem amount (h : m≤n) (c : Bool) : total (answer n m c)=m+c.toNat := by
  rw [answer,total,count,if_pos h,Nat.add_comm]

theorem selected (g : pre u c r n m) (h : m≤n) (l : span n≤r) :
    marked (relay r n u) (pins r n) (answer n m c) := by
  have z := long n
  have q : n≤r := by unfold span at l;omega
  refine ⟨(List.getElem?_append_left (List.getElem?_eq_some_iff.mp g.1).choose).trans g.1,?_⟩
  have d : layer (packets n) (3*r+1)=row r (list n).length++center r := by
    rw [packets,shape,row,span,copies.back]
    rfl
  unfold relay
  rw [d,center]
  exact locateAll g.2.1 (Nat.le_trans h q) (small q) _

theorem given (g : pre u c r n m) :
    size (relay r n u)=5*(bias r n+(m+c.toNat)) ∧
      ∃w,Maps (relay r n u) w := by
  obtain ⟨v,h,l⟩ := g.2.2
  have j : Maps (relay r n u) (v++layer (packets n) (3*r+2)) :=
    Weft.joined h (transfer _ _)
  refine ⟨?_,_,j⟩
  have e : out 4 (relay r n u)=_ := j.2
  rw [size,e,List.length_append,l,packets,sent,bias]
  omega

theorem result (g : pre u c r n m) (h : m≤n) (l : span n≤r) (e : z.length=span n) :
    let v := patch (relay r n u) (pins r n) z
    marked v (pins r n) z ∧
    Maps v (out 4 v) ∧ (out 4 v).length=5*(bias r n+total z) := by
  have a := selected g h l
  have f := pinsClean l
  have p : z.length=(answer n m c).length := e.trans (names _ _ _).symm
  obtain ⟨w,v,y⟩ := given g
  refine ⟨changed f a p,edited y _ _,?_⟩
  have d := shift f a p
  rw [w,amount h] at d
  unfold size at d
  omega


end Rule30.ForwardLoom.Bobbin.Trit.Tally
