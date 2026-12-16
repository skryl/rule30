import Rule30.ForwardLoomTandemOutput

/-! The two commands come from one cyclic tag tape. The optional
record at the second contact is still ahead of the earlier write. -/
namespace Rule30.ForwardLoom.Tandem
open Seam

def firstAge (w : Word) := 23+4*w.length
def secondAge (w : Word) (b : Bool) := 27+2*b.toNat+4*w.length

theorem prior (b : Bool) : Prefix [false,b,false] (!b) b.toNat := by
  have g : Prefix [false] true 0 := entered 0
  have p := (g.snoc (b:=b) (by cases b <;> rfl)).snoc (b:=false) rfl
  cases b <;> exact p

theorem fired (b c : Bool) (w : Word) :
    issued (after (source b c w) (firstAge w))=(if b then loop else []) := by
  have g : Prefix [false] true 0 := entered 0
  have e : firstAge w=age ([false]++b::false::c::w) [false] 0+1 := by
    simp [age,steps,firstAge];omega
  rw [e,combine]
  change issued (after (after (start ([false]++b::false::c::w)) _) 1)=_
  rw [(g.path _).same]
  cases b <;> rfl

theorem pending (b c : Bool) (w : Word) :
    Path (source b c w) (secondAge w b-1) (entry (!b) (c::w) b.toNat) := by
  have e : secondAge w b-1=age ([false,b,false]++c::w) [false,b,false] b.toNat := by
    simp [age,steps,secondAge];omega
  rw [e]
  exact (prior b).path (c::w)

theorem issuedNext (b c : Bool) (w : Word) :
    issued (after (source b c w) (secondAge w b))=reply b c := by
  have h (t : Nat) (e : t=secondAge w b-1) :
      after (source b c w) t=entry (!b) (c::w) b.toNat := e.symm ▸ (pending b c w).same
  rw [show secondAge w b=secondAge w b-1+1 by unfold secondAge;omega,combine,h _ rfl]
  cases b <;> cases c <;> rfl

theorem continueTag (b c : Bool) (h : (b && c)=false) :
    Prefix [false,b,false,c] (b || c) (b.toNat+c.toNat) := by
  have g := (prior b).snoc (b:=c) (by cases b <;> cases c <;> first | rfl | contradiction)
  cases b <;> cases c <;> first | exact g | contradiction

end Rule30.ForwardLoom.Tandem
