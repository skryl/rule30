import Rule30.GridRevisitMajorityHigherTripleBranch
import Rule30.BobbinRelayRailTwentyThreeParallelFieldStream
import Rule30.BobbinRelayRailTwinStageCycle
import Rule30.LampStopBorrowCut

/-!
The high bit leaves the same half-row to the west of both kinds
of transition. Install an arbitrary following stream in that half-row.
A prefix of r high pairs in the stream requires exactly 2r blank
cells in the stock at contact, leaving these cells available as digits.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Shift
open Diagonal.Packets (readAt realize inward basePair read_realize)
open HiddenTile.Relay (put)

def series (r : Nat) (f : Diagonal.Tape) : Diagonal.Tape := fun t =>
  if t<r then (true,true) else f (t-r)

def cells (f : Diagonal.Tape) : Tape := fun i => realize f (-↑i)
def stock (f : Diagonal.Tape) := Repeat.unscan [hot] (cells f)
def stage (r : Nat) (f : Diagonal.Tape) := stock (series r f)

variable {x : Row} {p : Int} {s : Tape} {b : Bool} {f : Diagonal.Tape} {r i k : Nat}

private theorem block (h : i+k<r) :
    Diagonal.Packets.recover (series r f) k i=if k=0 then (true,true) else (false,false) := by
  induction k generalizing i with
  | zero => rw [Diagonal.Packets.recover,series,if_pos (by omega),if_pos rfl]
  | succ k ih =>
    rw [Diagonal.Packets.recover,inward,Diagonal.Sections.drop,Nat.add_comm 1,Diagonal.undo,
      ih (i:=i+1) (by omega),ih (i:=i) (by omega),if_neg (by omega : k+1≠0)]
    cases k <;> rfl

theorem blank (r : Nat) (f : Diagonal.Tape) (h : i<2*r) : stage r f i=false := by
  have eq : ∀t<2*r,cells (series r f) t=fillTrace [hot] empty t := by
    intro t l
    rw [cells,realize,if_neg (by omega)]
    simp only [basePair,Int.neg_neg,show (↑t:Int).toNat=t by omega]
    rw [block (by omega)]
    match t with
    | 0 => rfl
    | 1 => rfl
    | m+2 =>
      rw [if_neg (by omega : (m+2)/2≠0)]
      split <;> rfl
  exact (Zero.Cycle.undo eq [hot] i h).trans (congrFun (Repeat.unpacked [hot] empty) i)

def behind (x : Row) (p : Int) : Tape := fun i => x (p-1-↑i)

/-- The fourth field also allows a diagnostic repair. -/
structure Entry (x : Row) (p : Int) (b : Bool) (s : Tape) : Prop where
  lead : x p=true
  side : x (p+1)=(!b)
  pair : (x (p+2) || x (p+3))=true
  low : b=true → x (p+2)=false
  stored : behind x p=s

theorem Entry.repair (h : Entry x p b s) :
    Entry (put x (p+1) true) p false s := by
  refine ⟨by rw [put,if_neg (by omega),h.lead],by rw [put,if_pos rfl];rfl,?_,
    by simp,?_⟩
  · rw [put,put,if_neg (by omega),if_neg (by omega),h.pair]
  funext i
  rw [behind,put,if_neg (by omega)]
  exact congrFun h.stored i

theorem transferAt (high : x p=true) (stored : behind x p=s) :
    behind (Rule30.run x 1) (p+1)=fill hot s := by
  rw [←stored]
  funext i
  match i with
  | 0 =>
    simp only [behind,Rule30.run,Rule30.step,fill,Int.natCast_zero,Int.sub_zero,
      show p+1-1=p by omega,high]
    rfl
  | 1 =>
    simp only [behind,Rule30.run,Rule30.step,fill,Int.natCast_zero,Int.sub_zero,
      Int.natCast_one,show p+1-1=p by omega,show p-1+1=p by omega,high]
    rfl
  | i+2 =>
    simp only [behind,Rule30.run,Rule30.step,fill,push,localRule]
    rw [show p+1-1-↑(i+2:Nat)-1=p-1-↑(i+2:Nat) by omega,
      show p+1-1-↑(i+2:Nat)+1=p-1-↑i by omega,
      show p+1-1-↑(i+2:Nat)=p-1-↑(i+1:Nat) by omega]

theorem Entry.transfer (h : Entry x p b s) :
    behind (Rule30.run x 1) (p+1)=fill hot s := transferAt h.lead h.stored

theorem serialAt (high : x p=true) (stored : behind x p=stock f) :
    readAt (Rule30.run x 1) p=f := by
  have e : behind (Rule30.run x 1) (p+1)=cells f :=
    (transferAt high stored).trans (Repeat.packed [hot] _)
  have a (t : Nat) (i : Int) (l : i+t≤p) :
      Rule30.run (Rule30.run x 1) t i=Rule30.run (realize f) t (i-p) := by
    have c : Rule30.run (Rule30.run x 1) t i=Rule30.run (fun j => realize f (j-p)) t i := by
      apply light_cone
      intro j _ m
      have d := congrFun e (p-j).toNat
      rw [behind,cells,show p+1-1-↑(p-j).toNat=j by omega,show -↑(p-j).toNat=j-p by omega] at d
      exact d
    rw [c]
    clear c l
    induction t generalizing i with
    | zero => rfl
    | succ t ih =>
      rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih,
        show i-1-p=i-p-1 by omega,show i+1-p=i-p+1 by omega]
  funext t
  have z : readAt (realize f) 0 t=f t := read_realize f 0 t
  rw [←z,readAt,readAt,a _ _ (by omega),a _ _ (by omega)]
  congr 2 <;> omega

theorem Entry.serial (h : Entry x p b (stock f)) :
    readAt (Rule30.run x 1) p=f := serialAt h.lead h.stored

theorem Entry.pulse (h : Entry x p b s) :
    (Rule30.step x (p+1),Rule30.step x (p+2))=(b,b) := by
  rw [Rule30.step,Rule30.step,show p+1-1=p by omega,
    show p+1+1=p+2 by omega,show p+2-1=p+1 by omega,show p+2+1=p+3 by omega,
    localRule,localRule,h.pair,h.side,h.lead]
  cases b
  · simp
  rw [h.low rfl]
  rfl

theorem Entry.breaks (h : Entry x p b s) : Triple.failed x (p+2) ↔ b=true := by
  rw [Triple.failed,show p+2-1=p+1 by omega,h.pulse,show p+2+1=p+3 by omega,h.pair]
  cases b <;> decide

end Higher.Shift

end Rule30.Grid.Revisit.Majority
