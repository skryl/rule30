import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicDeepGate

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Compose all three levels without consuming any fresh pins after the literal step.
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

namespace Deep

inductive Op (α : Type) where
  | input (l : Lit α)
  | endTerm
  | endGroup

def encode (outer : Bool) (a : α → Bool) : Op α → List Tile
  | .input l => gate (l.neg ^^ !outer) (a l.key)
  | .endTerm => stop
  | .endGroup => reset

def chunk : Formula α → List (Op α)
  | [] => []
  | c::g => c.map Op.input ++ .endTerm::chunk g

def code : Circuit α → List (Op α)
  | [] => []
  | g::f => chunk g ++ .endGroup::code f

def build (outer : Bool) (a : α → Bool) : List (Op α) → List Tile
  | [] => []
  | l::ls => encode outer a l ++ build outer a ls

def part (outer : Bool) (a : α → Bool) (w : List (Op α)) := assemble (build outer a w)
def script (outer : Bool) (a : α → Bool) (f : Circuit α) (s : Tape) :=
  assemble enter (part outer a (code f) (assemble leave s))

def lengthTerm (g : Formula α) := 290*g.flatten.length+104*g.length
def priceTerm (g : Formula α) := 16*g.flatten.length+6*g.length
def rays (f : Circuit α) := lengthTerm f.flatten+186*f.length
def extra (f : Circuit α) := priceTerm f.flatten+10*f.length

theorem chain (outer : Bool) (a : α → Bool) (w v : List (Op α)) :
    build outer a (w++v)=build outer a w++build outer a v := by
  induction w <;> simp_all [build]

theorem issue (outer : Bool) (a : α → Bool) (w v : List (Op α)) :
    part outer a (w++v)=(fun s => part outer a w (part outer a v s)) := by
  funext s
  rw [part,chain,concatenate];rfl

theorem cons (outer : Bool) (a : α → Bool) (l : Op α) (w : List (Op α)) :
    part outer a (l::w)=(fun s => assemble (encode outer a l) (part outer a w s)) := by
  funext s
  rw [part,build,concatenate];rfl

theorem termWidth (outer : Bool) (a : α → Bool) (c : Clause α) :
    span (build outer a (c.map Op.input))=290*c.length := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    rw [List.map_cons,build,combined,ih,encode,sizeGate,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem chunkWidth (outer : Bool) (a : α → Bool) (g : Formula α) :
    span (build outer a (chunk g))=lengthTerm g := by
  induction g with
  | nil => rfl
  | cons c g ih =>
    rw [chunk,chain,combined,termWidth,build,combined,encode,sizeStop,ih]
    simp only [lengthTerm,List.flatten_cons,List.length_append,List.length_cons]
    omega

theorem total (outer : Bool) (a : α → Bool) (f : Circuit α) :
    span (build outer a (code f))=rays f := by
  induction f with
  | nil => rfl
  | cons g f ih =>
    rw [code,chain,combined,chunkWidth,build,combined,encode,sizeReset,ih]
    simp only [rays,lengthTerm,List.flatten_cons,List.flatten_append,List.length_append,List.length_cons]
    omega

theorem term (outer : Bool) (a : α → Bool) (c : Clause α) (hit clean : Bool) :
    Panel (mark (waitFor hit clean)) (mark (waitFor hit (clean && test (!outer) a c)))
      (part outer a (c.map Op.input)) (290*c.length) (16*c.length) := by
  induction c generalizing clean with
  | nil =>
    rw [show (clean && test (!outer) a [])=clean by simp [test]]
    exact idle _
  | cons l c ih =>
    have bit : (clean && test (!outer) a (l::c))=
        (clean && (a l.key ^^ (l.neg ^^ !outer)) && test (!outer) a c) := by
      simp only [test,List.all_cons,Lit.eval,Bool.and_assoc,Bool.xor_assoc]
    have t := check (l.neg ^^ !outer) (a l.key) (waitFor hit clean)
    rw [next] at t
    rw [bit,List.map_cons,cons,encode,List.length_cons,Nat.mul_succ,Nat.mul_succ,
      Nat.add_comm _ 290,Nat.add_comm _ 16]
    exact t.follow (ih _)

theorem group (outer : Bool) (a : α → Bool) (g : Formula α) (hit : Bool) :
    Panel (mark (ready hit)) (mark (ready (hit || found outer a g)))
      (part outer a (chunk g)) (lengthTerm g) (priceTerm g) := by
  induction g generalizing hit with
  | nil =>
    rw [show (hit || found outer a [])=hit by simp [found]]
    exact idle _
  | cons c g ih =>
    have u := term outer a c hit true
    rw [Bool.true_and,show waitFor hit true=ready hit by rfl] at u
    have t := u.follow (endGate _)
    rw [boundary] at t
    rw [chunk,issue,cons,encode,
      show (hit || found outer a (c::g))=(hit || test (!outer) a c || found outer a g) by
        simp only [found,List.any_cons,Bool.or_assoc],
      show lengthTerm (c::g)=290*c.length+104+lengthTerm g by
        simp only [lengthTerm,List.flatten_cons,List.length_append,List.length_cons];omega,
      show priceTerm (c::g)=16*c.length+6+priceTerm g by
        simp only [priceTerm,List.flatten_cons,List.length_append,List.length_cons];omega]
    exact t.follow (ih _)

theorem execute (outer : Bool) (a : α → Bool) (f : Circuit α) :
    Panel (mark .live) (mark .live) (part outer a (code f)) (rays f)
      (extra f+failures outer a f) := by
  induction f with
  | nil => exact idle _
  | cons g f ih =>
    have u := group outer a g false
    rw [Bool.false_or] at u
    have t := u.follow ((resetGate _).follow ih)
    rw [code,issue,cons,encode,
      show rays (g::f)=lengthTerm g+(186+rays f) by
        simp only [rays,lengthTerm,List.flatten_cons,List.flatten_append,List.length_append,
          List.length_cons];omega,
      show extra (g::f)+failures outer a (g::f)=
          priceTerm g+(10+(!found outer a g).toNat+(extra f+failures outer a f)) by
        simp only [extra,priceTerm,failures,List.flatten_cons,List.flatten_append,List.length_append,
          List.length_cons];omega]
    exact t

theorem compute (outer : Bool) (a : α → Bool) (f : Circuit α) :
    Panel (tag true) (tag true) (script outer a f)
      (14+(rays f+42)) (1+(extra f+failures outer a f+2)) :=
  launch.follow ((execute outer a f).follow recover)

end Deep

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
