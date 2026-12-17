import Rule30.BobbinLogicEnergyFrame
import Rule30.BobbinLogicEnergyOrder
import Rule30.BobbinLogicEnergyPayload
import Rule30.BobbinLogicEnergyDensity
import Rule30.BobbinLogicGateSource

/-! Literal binary source. One repeated input block suffices for any
multiplicity. The prescribed amount of amplification is fixed before
the run. The histories only certify the actual evolution. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Energy
open HiddenTile.Ivy.Fifo (Word line)
open Action (act below rep)
open Scale (unary)
set_option Elab.async false

def literal (p : Digit) (w : Tape) : Word := w.flatMap Gate.slot ++ List.replicate p.val false

theorem install (p : Digit) (w : Tape) : scan 0 (literal p w)=⟨p,w⟩ := by
  induction w with
  | nil => exact (show ∀q : Digit,scan 0 (literal q [])=⟨q,[]⟩ by decide) p
  | cons r w ih =>
    rw [show literal p (r::w)=Gate.slot r++literal p w by simp [literal],
      scan.append,Gate.slot.scanAt]
    change pre [r] (scan 0 (literal p w))=_
    rw [ih];rfl

theorem size (p : Digit) (w : Tape) : (literal p w).length=5*w.length+p.val := by
  induction w with
  | nil => simp [literal]
  | cons r w ih =>
    rw [show literal p (r::w)=Gate.slot r++literal p w by simp [literal],
      List.length_append,show (Gate.slot r).length=5 by rfl,ih,List.length_cons]
    omega

theorem Framed.raw {p : Digit} {n : Nat} {w a b v : Tape}
    (h : Framed (still p n) w a b v) (r : Nat) :
    let x := literal p (rep (a++w++b) r)
    read x (stamp x n)=⟨p,rep v r⟩ ∧
      line source x (stamp x (n+1))=children (rep v r) := by
  have c : (still p n).length=n := List.length_replicate
  obtain ⟨u,d⟩ := Scale.copies h.correct r
  have j := Scale.closes (a:=rep (a++w++b) r) (i:=still p n) (p:=p) (q:=p)
    (by rw [u,still.closes])
  rw [c,d] at j
  have e := congrArg State.ones j
  dsimp only
  constructor
  · rw [Fifo.exact,install,j]
  rw [stamp,produced,Fifo.exact,install,e]

theorem amplify (p : Digit) (w : Tape) (k n j : Nat)
    (h : 0<mass w) (b : mass w<5^k) (g : (36*k+35)*mass w+3+36*j≤n) :
    ∃a b,Framed (still p n) w a b (unary (5^j)) ∧
      ∀r : Nat,let x := literal p (rep (a++w++b) r)
               read x (stamp x n)=⟨p,unary (5^j*r)⟩ ∧
                 line source x (stamp x (n+1))=children (unary (5^j*r)) := by
  obtain ⟨s,l,e⟩ := emit w k (n-36*j) 4 h b (by omega)
  have c : (s++pump j).length=(still p n).length := by
    rw [List.length_append,l,pump.length,still,List.length_replicate];omega
  obtain ⟨a,b,f⟩ := frame (still p n) w _ c
  rw [Action.below.append,e,show [4]=unary 1 by rfl,pump.leading,Nat.mul_one] at f
  refine ⟨a,b,f,?_⟩
  intro r
  have d : unary (5^j*r)=rep (unary (5^j)) r := Action.rep.mul ..
  rw [d];exact f.raw _

end Rule30.ForwardLoom.Bobbin.Fifo.Energy
