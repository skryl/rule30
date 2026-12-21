import Rule30.GridRevisitMajorityHigherShiftStoreNand

/-!
A free continuation after the two-cell calculation. The incoming
pair supplies a live bit. The computed pair then controls an AND
and a subsequent negation. Changing only its upper cell tests the
dependence on the lower operand.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
open Diagonal (Digit Tape)
open Diagonal.Packets (readAt)
open LampStop.Borrow.Script (code)
open Word (Line)
set_option maxHeartbeats 2900000
set_option maxRecDepth 5000
set_option Elab.async false

def preparePair (k : Function) := code (script k)++[(true,true)]++hold
def transfer (k : Function) (f : Tape) := prepend (preparePair k) (load f)
def output (k : Function) (b : Bool) := !(low k b && other k b)

theorem prepared (k : Function) : (preparePair k).length=318 := by
  rw [preparePair,List.length_append,List.length_append,LampStop.Borrow.Script.size,size,held]
  rfl

variable {x : Row} {p : Int} {g u b : Bool} {f : Tape} {k : Function}

theorem issue (h : Line x p (false,b) (prepend (preparePair k) f)) :
    Loaded (run x 318) (p-318) (state (low k b) (other k b)) ∧
    readAt (run x 318) (p-318-1)=f := by
  have a : Supply x p (preparePair k) f := h.supply
  have z := beginAt (show LampStop.Borrow.Port x p b (preparePair k)
    from ⟨a.first,by simpa [readAt,run] using h.pair⟩)
  have w := evolve z a.first
  have v := a.later
  rw [prepared,show (↑(318:Nat):Int)=318 by rfl] at w v
  rw [preparePair,feed,List.foldl_append,List.foldl_append] at w
  change Loaded _ _ (result k b) at w
  exact ⟨trim w (fit k b).1 (fit k b).2,v⟩

theorem execute (h : Line x p (false,b) (transfer k f)) :
    Line (run x 468) (p-380) (false,output k b) f := by
  obtain ⟨a,s⟩ := issue h
  have q := nand a s
  rw [←run_add,show p-318-62=p-380 by omega] at q
  exact q

theorem codeLast : ∀g u : Bool,(state g u).bits.testBit 89=(g ^^ u) := by decide +kernel
theorem codeChange : ∀(g u : Bool),((state g u).bits ^^^ (state g (!u)).bits)=(1 <<< 89) := by
  decide +kernel

def interrupt (x : Row) (p : Int) := HiddenTile.Relay.put x (p+89) (!x (p+89))

theorem change (h : Loaded x p (state g u)) :
    Loaded (interrupt x p) p (state g (!u)) := by
  intro i l
  change i<90 at l
  by_cases e : i=89
  · subst i
    have a := h 89 (by change 89<90;decide)
    rw [show (↑(89:Nat):Int)=89 by rfl,codeLast] at a
    rw [interrupt,HiddenTile.Relay.put,show (↑(89:Nat):Int)=89 by rfl,if_pos rfl,a,codeLast]
    cases g <;> cases u <;> rfl
  have a := congrArg (fun r : Nat=>r.testBit i) (codeChange g u)
  simp only [Nat.testBit_xor,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at a
  simp [e,Ne.symm e] at a
  rw [interrupt,HiddenTile.Relay.put,if_neg (by omega),h _ l]
  exact a

theorem untouched (x : Row) (p : Int) :
    readAt (interrupt x p) (p-1)=readAt x (p-1) := by
  funext i
  rw [readAt,readAt]
  congr 1 <;> apply light_cone <;> intro j _ r <;> rw [interrupt,HiddenTile.Relay.put,if_neg (by omega)]

theorem intervene (h : Line x p (false,b) (transfer k f)) :
    let y := interrupt (run x 318) (p-318)
    Line (run y 150) (p-380) (false,output k b ^^ low k b) f := by
  obtain ⟨a,s⟩ := issue h
  have z := nand (change a) ((untouched _ _).trans s)
  have e : ∀x y : Bool,(!(x && !y))=((!(x && y)) ^^ x) := by decide
  rw [show p-318-62=p-380 by omega,e] at z
  exact z

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
