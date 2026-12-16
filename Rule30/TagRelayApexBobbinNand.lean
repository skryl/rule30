import Rule30.TagRelayApexBobbin
import Rule30.TagRelayApexBobbinNandCheck

/-! An autonomous Bobbin input with two independent record choices.
Only sites 205 and 200 vary. The first 468 ticks consume the first
record and restore the entire western continuation. -/
namespace Rule30.TagRelay.Apex.Bobbin.Nand
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source X Y B)
open ForwardLoom.Bobbin.Fifo (scan pop)
open Fir (view)
open Rule30.Packet (Has)
open Routing.Op (LeftEq)
set_option maxHeartbeats 2500000

def initial (a b : Bool) : Word := (if a then Y else B) ++ (if b then X else B)
def target (a b : Bool) : Nibble :=
  if a then if b then 4 else 14 else if b then 6 else 7
def west := Land.supply (carry 13 (Stream.tape program 0))
def Dock (x : Row) (a b : Bool) :=
  LeftEq (view x 200) west ∧ Has x 200 14 (packet a b)
def board (east : Row) (a b : Bool) : Row := fun j =>
  if j<200 then west (j-200)
  else if j<214 then (packet a b).testBit (j-200).toNat
  else east (j-214)
def input (a b : Bool) := board (fun _ => false) a b

theorem installed (east : Row) (a b : Bool) : Dock (board east a b) a b := by
  constructor
  · intro j l
    rw [view,board,if_pos (by omega),show (200:Int)+j-200=j by omega]
  intro j l
  rw [board,if_neg (by omega),if_pos (by omega),show ((200:Int)+↑j-200).toNat=j by omega]

theorem independent (east : Row) (a b c d : Bool) (j : Int) :
    board east a b j≠board east c d j ↔ (j=205 ∧ a≠c) ∨ (j=200 ∧ b≠d) := by
  by_cases lo : j<200
  · simp [board,lo,show j≠205 by omega,show j≠200 by omega]
  by_cases hi : j<214
  · rw [board,board,if_neg lo,if_pos hi,if_neg lo,if_pos hi]
    have v : ∀a b c d : Bool,∀k : Fin 14,
        (packet a b).testBit k.val≠(packet c d).testBit k.val ↔
          (k.val=5 ∧ a≠c) ∨ (k.val=0 ∧ b≠d) := by decide +kernel
    have e := v a b c d ⟨(j-200).toNat,by omega⟩
    simpa only [show (j-200).toNat=5 ↔ j=205 by omega,
      show (j-200).toNat=0 ↔ j=200 by omega] using e
  simp [board,lo,hi,show j≠205 by omega,show j≠200 by omega]

variable {x : Row} {a b : Bool}

theorem controls (g : Dock x a b) : x 205=a ∧ x 200=b := by
  have e : ∀u v : Bool,(packet u v).testBit 5=u ∧ (packet u v).testBit 0=v := by decide
  exact ⟨(g.2 5 (by decide)).symm.trans (e a b).1,(g.2 0 (by decide)).symm.trans (e a b).2⟩

theorem accepted (g : Dock x a b) : Prepared (run x 468) (target a b) := by
  have h : Has (view x 200) 0 14 (packet a b) := by simpa [Has,view] using g.2
  have p := receive (y:=carry 13 (Stream.tape program 0)) g.1 h
  have q := Home.Sixteen.Ready.after (k:=13) (y:=Stream.tape program 0) p
  have r : Home.Sixteen.orbit (view (run (view x 200) 260) (-109)) 13=run x 468 := by
    funext j
    rw [Home.Sixteen.orbit,Fir.view_run,Fir.view_run,Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rwa [r,show phase (land a b) 13=target a b by cases a <;> cases b <;> rfl] at q

theorem first (a b : Bool) :
    target a b∈labels ∧ state (target a b)=pop (scan 0 (initial a b)) :=
  by decide +revert +kernel

def block (i : Nibble) : Word :=
  match i.val with
  | 7 => B++[false]
  | 6 => X++[false]
  | 14 => B++X
  | 4 => X++X
  | 8 => X++Y
  | 1 => Y++Y
  | 0 => Y++X
  | _ => [false,false]

def active : List Nibble := [7,6,14,4,8,1,0,5]

theorem opened (a b : Bool) : target a b∈active ∧
    config source (initial a b) 5=CTS.initial source (block (target a b)) ∧
    ∀j : Fin 5,line source (initial a b) j.val≠[] := by
  cases a <;> cases b <;> exact ⟨by decide,rfl,by decide +kernel⟩

theorem closed (i : Nibble) (h : i∈active) :
    move i∈active ∧ scan 0 (block i)=state i ∧
    (i≠5 → config source (block i) 5=CTS.initial source (block (move i))) ∧
    ∀j : Fin 5,line source (block i) j.val=[] ↔ i=5 ∧ 2≤j.val := by
  simp only [active,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  all_goals first | exact fun _ => rfl | exact fun h => False.elim (h rfl)

end Rule30.TagRelay.Apex.Bobbin.Nand
