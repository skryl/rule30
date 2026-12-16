import Rule30.ForwardLoomSpindleRounds

/-! A diagnostic edit on the generated tail. No changes at all
are made to the two older records or to the western program. The
other two reach service before the changed one becomes the head. -/
namespace Rule30.ForwardLoom.Spindle
open HiddenTile.Holly (data)
open HiddenTile.Holly.Home.Nine
open Bobbin (stride high)

def low : Slots := ⟨false,false,false⟩
def raised : Slots := ⟨false,false,true⟩
def begin : Slots := ⟨true,false,false⟩

variable {x : Row} {f : Schedule} {s : Slots} {k n : Nat}

theorem At.swap (g : At x f k low) :
    x 7=false ∧ At (high x) f k raised ∧ ∀j,j≠7 → high x j=x j := by
  refine ⟨(g.word 7 (by decide)).symm,?_,Bobbin.one _⟩
  constructor
  · intro j l
    rw [Bobbin.one _ _ (by omega),g.base _ l]
  intro j h
  change j<8 at h
  have e : ∀r : Fin 8,(data 0).testBit r.val=
      (if (0:Int)+↑r.val=7 then true else (data 3).testBit r.val) := by decide
  change (data 0).testBit j=_
  have u : (data 3).testBit j=x (0+↑j) := g.word j (by change j<10;omega)
  rw [Bobbin.high,e ⟨j,h⟩,u]

theorem At.returned (g : At x f n s) (l : Loop f 0 n) : At x f 0 s := by
  have e : supply (feed f) (7*n)=supply (feed f) 0 := by simpa using l.repeats.same
  rw [At,Aligned,e] at g
  exact g

theorem stationary (g : At x (pace 0 true) 0 s) (k : Nat) :
    At (run x (stride*k)) (pace 0 true) 0 (rotate true s k) := by
  have h := g.after k
  have e : turns 0 k=k := by unfold turns;omega
  have w := lap 0 k true s
  rw [e] at w
  rw [w] at h
  by_cases p : k=0
  · subst k;exact h
  apply h.returned
  exact ⟨by omega,by intro j _;simp [pace,Nat.mod_one]⟩

def fresh (r : Nat) := stride*(6*r+1)

theorem renewed (r : Nat) : rotate true begin (6*r+1)=low := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show 6*(r+1)+1=6*r+1+records true+records true by
      rw [show records true=3 by rfl];omega,cycle,ih]

theorem edit (g : At x (pace 0 true) 0 begin) (r k : Nat) :
    let y := run x (fresh r)
    y 7=false ∧ (∀j,j≠7 → high y j=y j) ∧
    read (run y (stride*k))=rotate true low k ∧
    read (run (high y) (stride*k))=rotate true raised k := by
  have h := stationary g (6*r+1)
  rw [renewed] at h
  exact ⟨h.swap.1,h.swap.2.2,(stationary h k).read,(stationary h.swap.2.1 k).read⟩

theorem serving (g : At x (pace 0 true) 0 begin) (r : Nat) :
    let y := run x (fresh r)
    read (run y stride)=⟨false,false,true⟩ ∧
    read (run (high y) stride)=⟨false,true,true⟩ ∧
    read (run y (stride*2))=⟨false,true,true⟩ ∧
    read (run (high y) (stride*2))=⟨true,true,true⟩ ∧
    read (run y (stride*3))=⟨true,true,true⟩ ∧
    read (run (high y) (stride*3))=⟨true,true,false⟩ :=
  ⟨(edit g r 1).2.2.1,(edit g r 1).2.2.2,(edit g r 2).2.2.1,
    (edit g r 2).2.2.2,(edit g r 3).2.2.1,(edit g r 3).2.2.2⟩

theorem feedback (g : At x f k s) (a : f k=.trio) (b : f (k+1)=.toggle) :
    read (run x stride)=⟨s.b,s.c,!s.a⟩ ∧
    read (run x (stride+stride))=⟨s.b,s.c,(!s.a) ^^ (s.b && s.c)⟩ := by
  have h := g.step
  rw [a] at h
  have q := h.step
  rw [b,←run_add] at q
  exact ⟨h.read,q.read⟩

end Rule30.ForwardLoom.Spindle
