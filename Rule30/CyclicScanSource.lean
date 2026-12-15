import Rule30.CyclicScanRead
import Rule30.CyclicBankHalts

/-! Source semantics for every binary input, including odd length.
A missing low position contributes nothing. Rotating to phase one
changes the returning block from 1100 to 0011. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open CyclicBank (move beginTape program act Stops)

def state (e : Bool) (v : List Bool) : CTS.Config program :=
  ⟨if e then ⟨1,by decide⟩ else ⟨0,by decide⟩,v⟩
def odd (v : List Bool) := decide (v.length%2=1)
def emit (p : Pair) := act p.1 p.2
def live (e : Bool) := if e then [false,false,true,true] else [true,true,false,false]
def result (e : Bool) (p : Pair) := if p.1 then live e else []
def encode (v : List Bool) := CyclicBank.split v

theorem units (v : List Bool) : v.length≤2*(encode v).length := by
  match v with
  | [] => exact Nat.zero_le _
  | [a] => exact Nat.le_succ _
  | a::b::w =>
    have g := units w
    change (a::b::w).length≤2*((a,b)::encode w).length
    simp only [List.length_cons];omega

theorem pass (v older : List Bool) :
    move (beginTape (v++older)) v.length=
      state (odd v) (older++(encode v).flatMap emit) := by
  match v with
  | [] => rw [show (encode []).flatMap emit=[] by rfl,List.append_nil];rfl
  | [a] =>
    cases a <;> simp [move,iterateSource,beginTape,CTS.initial,CTS.next,program,
      state,odd,encode,CyclicBank.split,emit,act]
  | a::b::v =>
    change move (beginTape (a::b::(v++older))) (v.length+2)=_
    rw [Nat.add_comm,CyclicBank.move.join,CyclicBank.pair,List.append_assoc,pass v]
    have q : odd (a::b::v)=odd v := by
      unfold odd;apply decide_eq_decide.mpr;simp only [List.length_cons];omega
    rw [q,show encode (a::b::v)=(a,b)::encode v by rfl,List.flatMap_cons,List.append_assoc]
    rfl

theorem pairPass (e a : Bool) (v : List Bool) :
    move (state e (a::a::v)) 2=state e (v++if a then live e else []) := by
  cases e <;> cases a <;> simp [move,iterateSource,state,CTS.next,program,live,List.append_assoc]

theorem processPair (e : Bool) (p : Pair) (v : List Bool) :
    move (state e (emit p++v)) (emit p).length=state e (v++result e p) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b
  · change state e v=state e (v++[])
    rw [List.append_nil]
  · exact pairPass e false v
  · exact pairPass e true v
  change move (state e (true::true::false::false::v)) 4=state e (v++live e)
  rw [show (4:Nat)=2+2 by decide,CyclicBank.move.join,pairPass]
  change move (state e (false::false::(v++live e))) 2=_
  rw [pairPass,if_neg (by decide),List.append_nil]

theorem preserve (e : Bool) (p : Pair) (v : List Bool) :
    move (state e (result e p++v)) (result e p).length=state e (v++result e p) := by
  rw [result]
  split
  · cases e
    · exact processPair false (true,true) v
    change move (state true (false::false::true::true::v)) 4=_
    rw [show (4:Nat)=2+2 by decide,CyclicBank.move.join,pairPass,if_neg (by decide),
      List.append_nil,pairPass]
    rfl
  rw [List.append_nil,List.nil_append];rfl

theorem sweep (e : Bool) (f g : Pair → List Bool)
    (h : ∀ p v, move (state e (f p++v)) (f p).length=state e (v++g p))
    (w : Input) (v : List Bool) :
    move (state e (w.flatMap f++v)) (w.flatMap f).length=state e (v++w.flatMap g) := by
  induction w generalizing v with
  | nil => simp [move,iterateSource]
  | cons r w ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,CyclicBank.move.join,
      List.append_assoc,h,List.append_assoc,ih,List.append_assoc]

theorem rounds (v : List Bool) :
    let e := odd v
    let w := encode v
    let a := w.flatMap emit
    let b := w.flatMap (result e)
    move (beginTape v) v.length=state e a ∧
    move (state e a) a.length=state e b ∧ move (state e b) b.length=state e b := by
  refine ⟨?_,?_,?_⟩
  · simpa only [List.append_nil,List.nil_append] using pass v []
  · simpa only [List.append_nil,List.nil_append] using
      sweep (odd v) _ _ (processPair (odd v)) (encode v) []
  simpa only [List.append_nil,List.nil_append] using
    sweep (odd v) _ _ (preserve (odd v)) (encode v) []

end Rule30.CyclicScan
