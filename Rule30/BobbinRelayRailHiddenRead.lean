import Rule30.BobbinRelayRailHiddenRun

/-!
A new instruction uses the formerly hidden bit as its first operand.
The output register exposes AND, XOR, and NOR in three separate cells.
A change to the old operand has no effect on the intermediate register.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Hidden
open RingScan Shadow.Control
set_option Elab.async false

def finish (y v : Bool) (f : Program) := passes (covered y v f) 2

def answer (v z : Bool) : Tape := register z (act z (hidden v))

theorem answers (v z : Bool) :
    answer v z 10=(v && z) ∧ answer v z 2=(v ^^ z) ∧
    answer v z 5=(!(v || z)) := by decide +revert +kernel

theorem fresh (y v : Bool) (f : Program) (i : Nat) (l : i<36) :
    passes (finish y v f) 3 (108+i)=answer v (f 0) i := by
  have h := restored y v f
  rw [expose f 0] at h
  have m (i : Nat) (l : i<36) : drop (finish y v f) 108 i=mask (f 0) i :=
    (congrFun h.tail i).trans (if_pos l)
  have e := congrFun (read (finish y v f) 108) i
  have a : inlet (finish y v f) 108=key (hidden v) := h.active
  rw [a,compare m _ l,output _ _ _ l] at e
  exact e

theorem continues (y v : Bool) (f : Program) :
    Contact.Ready (passes (finish y v f) 3) 144 (act (f 0) (hidden v)) (stock f 1) :=
  (Contact.advance (n:=72) (restored y v f)).2

theorem operand (y v : Bool) (f : Program) : finish y v f 110=f 0 := by
  have h := restored y v f
  rw [expose f 0] at h
  exact (congrFun h.tail 2).trans (literal (f 0))

theorem far (y : Bool) (f : Program) (i : Nat) (hi : 12≤i) :
    input y f (108+i)=steps (stock f 0) 8 i := by
  rw [input,Rec.concat,if_neg (by omega),show 108+i-36=36+(36+i) by omega,
    Contact.instruction,Rec.concat,if_neg (by omega),show 36+(36+i)-36=36+i by omega,
    loadWindow _ _ _ (by omega)]
  have e (j : Nat) (l : 6≤j) :
      packed true (stock2 f) (36+j)=steps (stock2 f) 3 j := by
    rw [packed,Rec.concat,if_neg (by omega),show 36+j-36=j by omega,loadWindow _ _ _ l]
  rw [shifted e 3 i (by omega)]
  rfl

theorem background {f : Program} {j k : Nat} (pos : 0<k)
    (cycle : ∀ i,f (j+k+i)=f (j+i)) :
    ∃ n p, 0<p ∧ ∀ y, Repeats (input y f) n p := by
  obtain ⟨b,p,hp,r⟩ := ultimate pos cycle
  refine ⟨124+b,p,hp,fun y i l => ?_⟩
  rw [show i=108+(i-108) by omega,Nat.add_assoc,
    far _ _ _ (by omega),far _ _ _ (by omega)]
  exact Rec.window _ _ _ _ (by omega) (fun m _ e => r _ (by omega))

theorem independent (y y' : Bool) (f : Program) (i : Nat) (h : 36≤i) :
    input y f i=input y' f i := by
  rw [input,input,Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Hidden
