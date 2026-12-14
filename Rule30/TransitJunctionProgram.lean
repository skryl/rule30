import Rule30.TransitPanelProgram

/-!
One launch per instruction. The upper gate writes a Boolean
answer into the scan's stop bit. The lower gate uses this same bit
to conditionally modify both of its other operands.
-/
namespace Rule30.Transit.Junction
open Panel

def odd (n : Nat) := decide (n%2=1)
def mid (n : Nat) := odd (n/2)
def high (n : Nat) := odd (n/4)

def input (f : Test) (n : Nat) : Data :=
  ⟨mid n,high n,!odd n ^^ f (mid n) (high n)⟩

def output (n : Nat) : Data := ⟨mid n,high n,!odd n⟩

def rotate (x : Data) : Data := ⟨x.d,x.a,x.b⟩

def logic (f : Test) : Command :=
  ⟨⟨false,fun _ => false,f⟩,fun _ _ => true⟩

def bottom : Command :=
  ⟨⟨true,fun d => !d,fun d e => !d && e⟩,fun _ _ => true⟩

def change (s : Data) : Data :=
  ⟨!s.a,s.b ^^ !s.a,s.d ^^ (!s.a && s.b)⟩

theorem changed (s : Data) : bottom.op.act s=change s := by
  simp only [bottom,Gate.act,change,Bool.xor_true]

theorem next (n : Nat) : odd (n+1)= !odd n := by
  by_cases h : n%2=1
  · simp [odd,h,show (n+1)%2=0 by omega]
  simp [odd,show n%2=0 by omega,show (n+1)%2=1 by omega]

theorem complete (f : Test) (s : Data) (h : Nat) :
    let d := !(s.d ^^ f s.a s.b)
    let n := 8*h+4*s.b.toNat+2*s.a.toNat+d.toNat
    input f n=s ∧ odd n=d ∧ n/8=h := by
  dsimp only
  obtain ⟨a,b,c⟩ := s
  have eq (b : Bool) : b.toNat≤1 := by cases b <;> decide
  have v (a b c : Bool) :
      let n := 8*h+4*b.toNat+2*a.toNat+c.toNat
      mid n=a ∧ high n=b ∧ odd n=c ∧ n/8=h := by
    dsimp only [mid,high,odd]
    have cv (n : Nat) (x : Bool) (e : n%2=x.toNat) : decide (n%2=1)=x := by
      rw [e];cases x <;> decide
    have x := eq a
    have y := eq b
    have z := eq c
    exact ⟨cv _ _ (by omega),cv _ _ (by omega),cv _ _ (by omega),by omega⟩
  dsimp only
  obtain ⟨u,y,z,w⟩ := v a b (!(c ^^ f a b))
  rw [input,u,y,z,w,Bool.not_not]
  simp

theorem residue (n : Nat) : output (n%8)=output n := by
  simp [output,mid,high,odd,show n%8/2%2=n/2%2 by omega,
    show n%8/4%2=n/4%2 by omega,show n%8%2=n%2 by omega]

theorem repeated (f : Test) (n : Nat) : input f (16+n)=input f n := by
  simp [input,mid,high,odd,show (16+n)/2%2=n/2%2 by omega,
    show (16+n)/4%2=n/4%2 by omega,show (16+n)%2=n%2 by omega]

theorem follows (n : Nat) : change (rotate (output n))=rotate (output (n+1)) := by
  have h : ∀ t : Fin 8, change (rotate (output t.val))=rotate (output (t.val+1)) := by
    decide +kernel
  have v := h ⟨n%8,by omega⟩
  have b : output (n%8+1)=output (n+1) := by
    rw [← residue (n%8+1),Nat.mod_add_mod,residue]
  simpa only [residue,b] using v

theorem response (n : Nat) :
    let u := output n
    (output (n+1)).d= !u.d ∧ (output (n+1)).a=(u.a ^^ !u.d) ∧
      (output (n+1)).b=(u.b ^^ (!u.d && u.a)) := by
  have h := (follows n).symm
  exact ⟨congrArg Data.a h,congrArg Data.b h,congrArg Data.d h⟩

end Rule30.Transit.Junction
