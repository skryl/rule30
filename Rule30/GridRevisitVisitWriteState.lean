import Rule30.GridRevisitVisitWriteRoutes

/-!
This variant restores the five low cells and writes a selected XOR
on the sixth. The six-cell interface is closed under every opcode.
All other western data are unrestricted.
-/
namespace Rule30.Grid.Revisit.Visit.Write
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {n i j a r : Nat} {q : Phase4} {b : Bool}
open Command (Opcode)
open Logic (Six chunk)
variable {s : Tape} {u : Opcode}

def Data (s : Tape) (a : Nat) (b : Bool) :=
  Stores s (phase 0 a) false ∧ s 5=b

def evaluate (u : Opcode) (a : Nat) (b : Bool) :=
  b ^^ u.val.testBit (a%4)

def applyTo (u : Opcode) (s : Tape) :=
  fillTrace (payload u).reverse (fillTrace (stack (count u)) s)

theorem closed (u : Opcode) {j : Nat} (h : Six s (chunk 0 false (j%8))) :
    (∀k<5,applyTo u s k=s k) ∧
    applyTo u s 5=evaluate u j (s 5) := by
  let m := count u
  have w (k : Nat) (l : k<6) :
      fillTrace (stack m) s k=side 0 false (j+m) k := by
    rw [←Visit.add]
    exact fillLocalMany (fun r l => (h r l).trans (Logic.rotate 0 false j r l).symm)
      _ k l
  have d : Six (fillTrace (stack m) s) (chunk 0 false ((j+m)%8)) :=
    fun k l => (w _ l).trans (Logic.rotate 0 false _ _ l)
  have g := d.feed (payload u).reverse
  have f : ∀v : Opcode, ∀r : Fin 8,
      Repeat.manyBits (payload v).reverse (chunk 0 false ((r.val+count v)%8))%64 =
      (chunk 0 false r.val ^^^ if v.val.testBit (r.val%4) then 32 else 0) :=
    by decide +kernel
  have z := f u ⟨j%8,by omega⟩
  change Repeat.manyBits _ (chunk 0 false ((j%8+count u)%8))%64=
    (chunk 0 false (j%8) ^^^ if u.val.testBit (j%8%4) then 32 else 0) at z
  rw [show (j%8+count u)%8=(j+m)%8 by unfold m;omega,show j%8%4=j%4 by omega] at z
  have e (r : Nat) (l : r<6) :
      applyTo u s r=(s r ^^ ((u.val.testBit (j%4)) && (r==5))) := by
    have q := congrArg (fun w : Nat => w.testBit r) z
    dsimp only at q
    rw [show 64=2^6 from rfl,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,
      Nat.testBit_xor,←h _ l,←g _ l] at q
    have low : ∀b : Bool,∀i : Fin 6,(if b then 32 else 0 : Nat).testBit i.val=
        (b && (i.val==5)) := by decide +kernel
    exact q.trans (congrArg (fun z => s r ^^ z) (low _ ⟨r,l⟩))
  constructor
  · intro k l
    rw [e k (by omega),show (k==5)=false by simp;omega]
    simp
  rw [e 5 (by decide),evaluate]
  simp

end Rule30.Grid.Revisit.Visit.Write
