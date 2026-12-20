import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicGate

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Every literal occurrence uses one 144-ray check, regardless of
sign. A clause ends with a 186-ray pulse test. The physical costs
are affine in the numbers of literal occurrences and clauses.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

abbrev Inst (α : Type) := Option (Lit α)

def emit (outer : Bool) (a : α → Bool) : Inst α → List Tile
  | none => close
  | some l => gate (l.neg ^^ outer) (a l.key)

def code : Formula α → List (Inst α)
  | [] => []
  | c::f => c.map some ++ none :: code f

def material (outer : Bool) (a : α → Bool) : List (Inst α) → List Tile
  | [] => []
  | l::ls => emit outer a l ++ material outer a ls

def extra (f : Formula α) := 8*f.flatten.length+10*f.length
def rays (f : Formula α) := 144*f.flatten.length+186*f.length

def part (outer : Bool) (a : α → Bool) (w : List (Inst α)) :=
  assemble (material outer a w)

def script (outer : Bool) (a : α → Bool) (f : Formula α) := part outer a (code f)

theorem concatenate (u v : List Tile) (s : Tape) :
    assemble (u++v) s=assemble u (assemble v s) := by
  induction u <;> simp_all [assemble]

theorem combined (u v : List Tile) : span (u++v)=span u+span v := by
  induction u <;> simp_all [span,Nat.add_assoc]

theorem chain (outer : Bool) (a : α → Bool) (w v : List (Inst α)) :
    material outer a (w++v)=material outer a w++material outer a v := by
  induction w <;> simp_all [material]

theorem issue (outer : Bool) (a : α → Bool) (w v : List (Inst α)) :
    part outer a (w++v)=(fun s => part outer a w (part outer a v s)) := by
  funext s
  rw [part,chain,concatenate];rfl

theorem cons (outer : Bool) (a : α → Bool) (l : Inst α) (w : List (Inst α)) :
    part outer a (l::w)=(fun s => assemble (emit outer a l) (part outer a w s)) := by
  funext s
  rw [part,material,concatenate];rfl

theorem termWidth (outer : Bool) (a : α → Bool) (c : Clause α) :
    span (material outer a (c.map some))=144*c.length := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    rw [List.map_cons,material,combined,ih,emit,sizeGate,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem total (outer : Bool) (a : α → Bool) (f : Formula α) :
    span (material outer a (code f))=rays f := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    rw [code,chain,combined,termWidth,material,combined,emit,sizeClose,ih]
    simp only [rays,List.flatten_cons,List.length_append,List.length_cons]
    omega

theorem term (outer : Bool) (a : α → Bool) (c : Clause α) (q : Bool) :
    Panel (tag q) (tag (q && test outer a c)) (part outer a (c.map some))
      (144*c.length) (8*c.length) := by
  induction c generalizing q with
  | nil =>
    rw [show (q && test outer a [])=q by simp [test]]
    exact idle _
  | cons l c ih =>
    have bit : (q && test outer a (l::c))=
        (update q (l.neg ^^ outer) (a l.key) && test outer a c) := by
      simp only [test,List.all_cons,Lit.eval,update,Bool.and_assoc,Bool.xor_assoc]
    rw [bit,List.map_cons,cons,emit,List.length_cons,Nat.mul_succ,Nat.mul_succ,
      Nat.add_comm _ 144,Nat.add_comm _ 8]
    exact (check _ _ _).follow (ih _)

theorem compute (outer : Bool) (a : α → Bool) (f : Formula α) :
    Panel (tag true) (tag true) (script outer a f) (rays f) (extra f+tally outer a f) := by
  induction f with
  | nil => exact idle _
  | cons c f ih =>
    have u := term outer a c true
    rw [Bool.true_and] at u
    have t := u.follow ((save _).follow ih)
    rw [script,code,issue,cons,emit,
      show rays (c::f)=144*c.length+(186+rays f) by
        simp only [rays,List.flatten_cons,List.length_append,List.length_cons];omega,
      show extra (c::f)+tally outer a (c::f)=
          8*c.length+(10+(test outer a c).toNat+(extra f+tally outer a f)) by
        simp only [extra,List.flatten_cons,List.length_append,List.length_cons,tally];omega]
    exact t

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
