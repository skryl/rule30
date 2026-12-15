import Rule30.HiddenTileProgram

/-!
Intermediate source observations. Parity after processing a and b
predicts a conditional write on the generated tape. The accepting
tape reaches the marked phase with a singleton one. Its immediate
neighbor on the third input grows indefinitely and never reports.
-/
namespace Rule30.HiddenTile.Script

def state (n : Nat) (a b c : Bool) := go (start (word n a b c))

theorem size (n : Nat) (a b c : Bool) :
    (state n a b c (8*n+2)).tape.length=1+8*n+a.toNat+3*b.toNat := by
  rw [state,add]
  unfold word
  rw [(firstPass n _).endAt]
  have h (w : Word) : (go (start (a::b::c::w)) 2).tape.length=
       1+w.length+a.toNat+3*b.toNat := by
    cases a <;> cases b <;>
      simp [go,iterateSource,CTS.next,CTS.initial,start,program] <;> omega
  rw [show [a,b,c]++copies made n=a::b::c::copies made n by rfl,h,length]
  rfl

theorem parity (n : Nat) (a b c : Bool) :
    decide ((state n a b c (8*n+2)).tape.length%2=0)=(a ^^ b) := by
  rw [size]
  cases a <;> cases b <;> simp <;> omega

theorem read (n : Nat) (a b c : Bool) :
    (state n a b c (16*n+3)).phase.val=3 ∧
    ((state n a b c (16*n+3)).tape.head?.getD false)=(!a && b) ∧
    target.emit (state n a b c (16*n+3)).phase
      ((state n a b c (16*n+3)).tape.head?.getD false)=(if !a && b then [true] else []) := by
  rw [state,(passes n a b c).endAt]
  cases a <;> cases b <;> cases c <;> exact ⟨rfl,rfl,rfl⟩

theorem fresh (n : Nat) (c : Bool) :
    (state n false true c (16*n+3)).tape=([true,false,false]++if c then [false] else []) ∧
    (state n false true c (16*n+4)).tape=((if c then [false,false,false] else [false,false])++[true]) ∧
    (state n false true c (16*n+6+c.toNat)).tape=[true] ∧
    (state n false true c (16*n+6+c.toNat)).phase.val=6+c.toNat := by
  have step (k : Nat) : state n false true c (16*n+3+k)=go (three (tail false true c)) k := by
    rw [state,add,(passes n false true c).endAt]
  rw [show 16*n+6+c.toNat=16*n+3+(3+c.toNat) by omega,step,show 16*n+4=16*n+3+1 by omega,step]
  rw [state,(passes n false true c).endAt]
  cases c <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem forever (n k : Nat) : state n false true true (16*n+8+8*k)=start (copies grow (k+2)) := by
  induction k with
  | zero =>
    rw [state,show 16*n+8+8*0=16*n+3+5 by omega,add,(passes n false true true).endAt]
    rfl
  | succ k ih =>
    unfold state at *
    rw [show 16*n+8+8*(k+1)=16*n+8+8*k+8 by omega,add,ih]
    exact (turn (k+1)).endAt

theorem unbounded (n k : Nat) :
    (state n false true true (16*n+8+8*k)).tape.length=8*(k+2) := by
  rw [forever]
  exact length grow _

end Rule30.HiddenTile.Script
