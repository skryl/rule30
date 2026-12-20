import Rule30.BobbinLogicReturnUniformOnline

/-!
A fixed population tile can use a different controller as the required
precision increases. These local lemmas concern the whole autonomous
write trace, with an arbitrary leading tape.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform.Reach
open Action (act rep)
open Branch (sec jump weight Same)
open Energy (mass)
set_option Elab.async false

def Distinguish (k n : Nat) (p : Digit) (l w c : Tape) :=
  ∀ a b, agree (setup p l w c a) (setup p l w c b) n → a % 5^k = b % 5^k

def Fixed (k : Nat) (p : Digit) (l w : Tape) (d m : Digit) :=
  ∃ n c, jump c=d ∧ weight c=m ∧ Distinguish k n p l w c

def Free (k : Nat) (p : Digit) (l w : Tape) := ∃ n c, Distinguish k n p l w c

def Strong (k : Nat) := ∀ p l w, 0<mass w → jump w ≠ 0 → ∀ d m, Fixed k p l w d m

variable {n k i : Nat} {w l c b : Tape} {p d m : Digit}

theorem Fixed.free (g : Fixed k p l w d m) : Free k p l w := by
  obtain ⟨n,c,_,_,u⟩ := g
  exact ⟨n,c,u⟩

theorem Distinguish.later (g : Distinguish k n p l w c) (e : n≤i) :
    Distinguish k i p l w c :=
  fun a b h => g a b (fun j t => h j (Nat.le_trans t e))

theorem Distinguish.change (g : Distinguish k n p l w c) (h : Same n b c) :
    Distinguish k n p l w b := by
  have f (a : Nat) : agree (setup p l w b a) (setup p l w c a) n := by
    intro j e
    have t : Same j (l++rep w a++b) (l++rep w a++c) :=
      (Branch.sameValid j).left _ (h.smaller e)
    have z := congrArg State.write (Block.follows p _ _ _ t)
    exact z
  intro x y e
  exact g x y (fun i z => ((f x i z).symm.trans (e i z)).trans (f y i z))

def phaseAt (p : Digit) (l : Tape) := p + jump l

theorem outgoing (p : Digit) (w : Tape) :
    (send p w).write = phaseAt p w := Affine.endAt _ _

theorem sections (a b : Tape) (p : Digit) :
    sec (a++b) p = sec a p ++ sec b (phaseAt p a) := by
  rw [sec,send.append,outgoing];rfl

theorem step (p : Digit) (l w c : Tape) :
    turn ⟨p,l++w++c⟩ =
    ⟨phaseAt (phaseAt (phaseAt p l) w) c,
      sec l p ++ sec w (phaseAt p l) ++ sec c (phaseAt (phaseAt p l) w)⟩ := by
  rw [turn,send.append,send.append]
  simp only [pre,outgoing]
  rfl

theorem clear (w : Tape) (z : jump w=0) (p : Digit) : phaseAt p w=p := by
  rw [phaseAt,z]; exact (show ∀ x : Digit,x+0=x by decide) _

theorem silent (z : jump w=0) (a : Nat) :
    turn (setup p l w c a) =
      setup (phaseAt (phaseAt p l) c) (sec l p) (sec w (phaseAt p l)) (sec c (phaseAt p l)) a := by
  have f : Branch.Quiet w := fun j => (outgoing ..).trans (clear w z j)
  have e : phaseAt (phaseAt p l) (rep w a) = phaseAt p l := by
    rw [phaseAt,add,z]
    exact (show ∀ q d : Digit,q+d*0=q by decide) _ _
  rw [setup,step,e,Branch.sec.rep f]
  rfl

theorem strong_zero : Strong 0 := by
  intro p l w _ _ d m
  exact ⟨0,Branch.standard d m,(Branch.standard.spec ..).1,(Branch.standard.spec ..).2,
    fun a b _ => by simp [Nat.mod_one]⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform.Reach
