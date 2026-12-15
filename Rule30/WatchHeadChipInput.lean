import Rule30.WatchHeadChipTerminal

/-! An effective tape reader, indexed outward from the pulse. These
functions generate initial data only. All theorem conclusions about
later rows use ordinary autonomous evolution. -/
namespace Rule30.HeadChip
open Packet Plan.Packed Ruler
open HeadLift (Rail Quiet)

def read (s : Tape) (p i : Nat) : Bool :=
  if i<(s 0).width then ((s 0).field p).testBit ((s 0).width-1-i)
  else read (rest s) (p+(s 0).shift) (i-(s 0).width)
termination_by i
decreasing_by have := (s 0).widths;omega

def input (q : Bool) (s : Tape) : Row := fun j =>
  if j<0 then read s 8 (-1-j).toNat else
    if j<5 then (marker q).testBit j.toNat else false

theorem read_deck (x : Row) (j : Int) (s : Tape) (p : Nat)
    (h : ∀ i : Nat,x (j-1-↑i)=read s p i) : Deck x j p s := by
  intro n
  induction n generalizing j s p with
  | zero => trivial
  | succ n ih =>
    rw [band]
    constructor
    · intro i l
      have e := h ((s 0).width-1-i)
      rw [read,if_pos (by omega),
        show (s 0).width-1-((s 0).width-1-i)=i by omega,
        show j-1-↑((s 0).width-1-i:Nat)=j-↑(s 0).width+↑i by omega] at e
      exact e.symm
    apply ih
    intro i
    have e := h ((s 0).width+i)
    rw [read,if_neg (by omega),Nat.add_sub_cancel_left,
      show j-1-↑((s 0).width+i:Nat)=j-↑(s 0).width-1-↑i by omega] at e
    exact e

theorem launch (q : Bool) (s : Tape) : Live (input q s) 0 q s := by
  constructor
  · intro i l
    rw [input,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]
  apply read_deck
  intro i
  rw [input,if_pos (by omega)]
  congr 1
  omega

theorem read_put (s : Tape) (c : Card) (p i : Nat) :
    read (put c s) p (c.width+i)=read s (p+c.shift) i := by
  rw [read]
  change (if c.width+i<c.width then _ else read s (p+c.shift) (c.width+i-c.width))=_
  rw [if_neg (by omega),Nat.add_sub_cancel_left]

theorem read_job (s : Tape) (u : Job) (p i : Nat) :
    read (u.build s) p (962+i)=read s (p+37) i := by
  rw [Job.build,show 962+i=243+(243+(243+(233+i))) by omega]
  erw [read_put,read_put,read_put,read_put]
  rfl

theorem read_load (us : Program) (s : Tape) (p i : Nat) :
    read (load us s) p (962*us.length+i)=read s (p+37*us.length) i := by
  induction us generalizing p with
  | nil => simp [load]
  | cons u us ih =>
    rw [load,List.length_cons,show 962*(us.length+1)+i=962+(962*us.length+i) by omega,
      read_job,ih,show p+37+37*us.length=p+37*(us.length+1) by omega]

theorem read_blank (p i : Nat) :
    read blank p i=(Card.pace.field (p+7*(i/233))).testBit (232-i%233) := by
  induction i using Nat.strongRecOn generalizing p with
  | ind i ih =>
    by_cases l : i<233
    · erw [read,Nat.div_eq_of_lt l,Nat.mod_eq_of_lt l,if_pos l]
      rfl
    have e : read blank p i=read blank (p+7) (i-233) := by
      erw [read,if_neg l]
      rfl
    rw [e,ih _ (by omega),show p+7+7*((i-233)/233)=p+7*(i/233) by omega,
      show (i-233)%233=i%233 by omega]

end Rule30.HeadChip
