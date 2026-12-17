import Rule30.BobbinLogicBranchSignature

/-! Five linear constraints on the child words. They hold without
any assumption on the incoming or outgoing first cursor. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Branch
open Action (act)
set_option Elab.async false

def sum (f : Digit → Digit) := f 0+f 1+f 2+f 3+f 4

def shifts (g : Digit → Tape) (j : Digit) := jump (g j)

def Compatible (g : Digit → Tape) :=
  ∀j,weight (g j)=sum (shifts g)+shifts g (j-1)-shifts g j

theorem total (w : Tape) : sum (shifts (sec w))=weight w :=
  (Affine.sumFive 0 1 w).2

theorem rule (i r : Digit) :
    weight (put i r) = weight [r] + jump (put (i-1) r) - jump (put i r) := by
  decide +revert +kernel

theorem law (w : Tape) (i : Digit) :
    weight (sec w i)=weight w+jump (sec w (i-1))-jump (sec w i) := by
  induction w generalizing i with
  | nil => rw [sec,sec,send.nil,send.nil];rfl
  | cons r w ih =>
    have packet (q : Digit) : sec (r::w) q=put q r++sec w (next q r) := by
      rw [sec,send.cons];rfl
    have g (a b c d e f : Digit) :
        a+b-c+(d+e-f)=a+d+(b+e)-(c+f) := by
      rw [(show ∀a b c d : Digit,a-b+(c-d)=a+c-(b+d) by decide),
        (show ∀a b c d : Digit,a+b+(c+d)=a+c+(b+d) by decide)]
    rw [packet,packet,joinWeight,joinJump,joinJump,rule,ih,
      (show ∀a b : Digit,next (a-1) b=next a b-1 by decide) i r,g]
    rw [←joinWeight];rfl

theorem necessary (w : Tape) : Compatible (sec w) := by
  intro j
  rw [total]
  exact law _ _

theorem Same.atChild {n : Nat} {u v : Tape} (h : Same (n+1) u v) (i : Digit) :
    Same n (sec u i) (sec v i) := by
  intro s l
  have f := h (i::s) (by simp [l])
  rw [act,act] at f
  exact (List.cons.inj f).2

theorem Same.jumpEq {n : Nat} {u v : Tape} (h : Same (n+1) u v) :
    jump u=jump v := by
  have a := h (0::List.replicate n 0) (by simp)
  rw [act,act,Affine.endAt,Affine.endAt] at a
  exact (show ∀x y : Digit,0+x=0+y → x=y by decide) _ _ (List.cons.inj a).1

theorem Same.matchEq {n : Nat} {u v : Tape} (h : Same (n+2) u v) : Match u v := by
  have e : shifts (sec u)=shifts (sec v) := funext (fun j => (h.atChild j).jumpEq)
  exact ⟨h.jumpEq,by rw [←total,←total,e]⟩

theorem forced {n : Nat} {g : Digit → Tape} {w : Tape}
    (h : ∀j,Same (n+2) (sec w j) (g j)) : Compatible g := by
  have e : shifts g=shifts (sec w) := funext (fun j => (h j).matchEq.1.symm)
  intro j
  rw [e,←(h j).matchEq.2]
  exact necessary _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Branch
