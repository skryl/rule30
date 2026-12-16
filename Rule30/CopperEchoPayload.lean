import Rule30.CopperEchoRenew

/-! The marker makes one circuit per payload generation. Its full-period width preserves the simulated program phase. -/
namespace Rule30.Copper.Echo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add)
open GuardFork (blocks zeros)
open Atlas (large span)
set_option maxRecDepth 4096
variable {p : Program}

def aligned (s : Config p) (v : Word) := cfg p (24*s.phase.val) v

theorem rotate (p : Program) (k : Nat) (v : Word) :
    cfg p (24*k) v=cfg p (24*(k%p.size)) v := by
  simp [cfg,span,Nat.mul_mod_mul_left]

theorem symbolStep (p : Program) (k : Fin p.size) (b : Bool) (w : Word) :
    after (cfg p (24*k.val) (symbol b++w)) 24=
      cfg p (24*(k.val+1)) (w++if b then encode (p.rules k) else []) := by
  rw [symbol,List.append_assoc,List.cons_append,show (24:Nat)=17+(1+6) from rfl]
  rw [add,skip,add]
  change after (CTS.next (cfg p (24*k.val+17) (b::(zeros 6++w)))) 6=_
  rw [step,payloadRule,List.append_assoc,skip,show 24*k.val+17+1+6=24*(k.val+1) by omega]

/-- Insert a marker between the original suffix and the newly emitted
payload. At a symbol boundary the tape is recovered just by taking the
two encoded parts, in order. -/
def Split (s : Config p) (m : Word) (r : Config (program p)) :=
  ∃ u v, s.tape=u++v ∧ r=aligned s (encode u++(m++encode v))

theorem traverse (s : Config p) (m u v : Word) (e : s.tape=u++v) :
    let z := aligned s (encode u++(m++encode v))
    let y := after s u.length
    after z (24*u.length)=aligned y (m++encode y.tape) := by
  induction u generalizing s v with
  | nil =>
    dsimp only
    rw [List.length_nil,Nat.mul_zero]
    change aligned s ([]++(m++encode v))=aligned s (m++encode s.tape)
    rw [e];rfl
  | cons b u ih =>
    obtain ⟨k,w⟩ := s
    change w=(b::u)++v at e
    subst w
    let s : Config p := ⟨k,(b::u)++v⟩
    let x := if b then p.rules k else []
    have h : (CTS.next s).tape=u++(v++x) := by
      cases b <;> simp [CTS.next,s,x]
    have y := ih (CTS.next s) (v++x) h
    dsimp only
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ 24,add]
    change after (after (cfg p (24*k.val)
      ((symbol b++encode u)++(m++encode v))) 24) _=_
    rw [List.append_assoc,symbolStep,rotate]
    have h₁ : (if b then encode (p.rules k) else [])=encode x := by cases b <;> rfl
    rw [h₁,List.append_assoc,List.append_assoc,←appended]
    exact y

def turn (s : Config p) := after s s.tape.length
def width (s : Config p) := span p + 24*s.tape.length
def batch (s : Config p) (first a : Bool) := guard p first a++encode s.tape
def deck (s : Config p) (first a : Bool) := aligned s (batch s first a)

theorem widthEq (s : Config p) (first a : Bool) :
    (deck s first a).tape.length=width s := by
  change (batch s first a).length=_
  rw [batch,List.length_append,guardSize,size];rfl

theorem generation (s : Config p) (first a : Bool) :
    after (deck s first a) (width s)=deck (turn s) false a := by
  have y := traverse s (label p a) s.tape [] (List.append_nil _).symm
  simp only [encode,blocks,List.append_nil] at y
  rw [width,add,deck,batch,aligned,renewed]
  exact y

end Rule30.Copper.Echo
