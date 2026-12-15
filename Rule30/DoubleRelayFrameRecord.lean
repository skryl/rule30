import Rule30.DoubleRelayFrameTag

/-!
Six transparent header digits and five body digits form a fixed
143-tick frame. A judgment uses two body digits followed by
three idle zeros. The repeated observer has no level counter.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Frame
open Wire (At Tape site flow)
open Fixed (Fit Clear)
open Blocks (Token clean work center give)

def Role.token : Role → Token
  | .debit b => if b then .use work else .idleY
  | .credit b => if b then .use give else .idleX
  | .bias b => .use (center b)
  | .last => .use Blocks.last
  | .judge => .use .finish

def Role.pad (r : Role) : Tape := if r=.judge then [0,0,0] else []
def Role.record (r : Role) := r.tagged++(r.token.tape++r.pad)

def parts (p : List Role) := p.flatMap fun r => r.token.role
def deck (p : List Role) := p.flatMap Role.record

theorem clearPad (r : Role) : Clear r.pad := by
  intro q
  unfold Role.pad
  split <;> cases q <;> rfl

theorem digits (r : Role) : r.record.length=11 := by
  cases r with
  | debit b | credit b | bias b => cases b <;> rfl
  | last | judge => rfl

theorem length (p : List Role) : (deck p).length=11*p.length := by
  induction p with
  | nil => rfl
  | cons r p ih =>
    change (r.record++deck p).length=_
    rw [List.length_append,List.length_cons,digits,ih]
    omega

theorem join (p r : List Role) : parts (p++r)=parts p++parts r := List.flatMap_append

theorem card (r : Role) (p : List Role) : parts (r::p)=r.token.role++parts p := rfl

theorem expansion (r : Role) (p : List Role) :
    deck (r::p)=r.tagged++(r.token.tape++(r.pad++deck p)) := by
  change (r.tagged++(r.token.tape++r.pad))++deck p=_
  simp only [List.append_assoc]

theorem fits (p : List Role) : Fit (clean (parts p)) (deck p) := by
  induction p with
  | nil => exact .stop
  | cons r p ih =>
    rw [expansion,card,clean,List.flatMap_append]
    apply Fit.extra (transparent _)
    have v := Fit.extra (clearPad r) ih
    cases r.token with
    | use k => simp only [Token.role,Token.tape,List.flatMap_cons,List.flatMap_nil,List.append_nil];exact v.prefix k.block
    | idleY => exact Fit.extra unitBit v
    | idleX => exact Fit.extra backBit v
    | hear b => exact Fit.extra (Blocks.transparent b) v

theorem action (r : Role) (q : Bool) :
    flow r.record q=flow (clean r.token.role) q := by
  rw [Role.record,joined,transparent r q,joined,clearPad r]
  cases r.token with
  | use k => simp [Token.role,Token.tape,clean]
  | idleY => exact unitBit q
  | idleX => exact backBit q
  | hear b => exact Blocks.transparent b q

variable {m : Nat} {x : Row} {q : Bool} {r : Role} {p : List Role}

theorem localRead (h : At m x (deck (r::p)) q) :
    read x (site m (deck (r::p)).length)=r ∧ x (site m (deck (r::p)).length)=q := by
  refine ⟨?_,h.bit⟩
  rw [expansion] at h ⊢
  exact known h

theorem next (h : At m x (deck (r::p)) q) :
    At m (run x 143) (deck p) (flow (clean r.token.role) q) := by
  have e := consume (ds:=r.record) (rs:=deck p) h
  rw [digits,action] at e
  exact e

theorem drift (m : Nat) (r : Role) (p : List Role) :
    site m (deck (r::p)).length-99=site m (deck p).length := by
  rw [length,List.length_cons,length]
  unfold site Window.center
  omega

end Rule30.Two.Feedback.Five.Watch.Fold.Frame
