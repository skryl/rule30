import Rule30.SuccinctWestBarrier
import Rule30.SuccinctStrip

/-! A long repeated block adjoining its matching western background
keeps a co-moving gate out of reach of every further eastern operand.
This holds with no cutoff in time and with both periods fixed. -/
namespace Rule30.Succinct.West.Barrier
set_option Elab.async false
set_option maxHeartbeats 1800000

def phase (a j : Nat) := a.testBit (66-j%67)

def periodic (a : Nat) : Tail (phase a) where
  lead := 0
  period := 67
  pos := by decide
  cycle i _ := by unfold phase;rw [Nat.add_mod_right]

def block (a : Nat) := Word.lit (List.ofFn (fun i : Fin 67 => a.testBit i.val))
def delay (a n : Nat) (w : Word) := Word.join (.copies n (block a)) w
def tape (a n : Nat) (w : Word) := between (phase a) (delay a n w)

theorem installed (a n : Nat) (w : Word) :
    (periodic a).machine.explicit.row (delay a n w).code=tape a n w := by
  rw [←Loader.equal,Tail.exact]
  rfl

theorem size (a n : Nat) (w : Word) :
    (delay a n w).width=n*67+w.width ∧
    (delay a n w).code.length=w.code.length+2*n.log2+91 := by
  have x : 6≤Nat.log2 67 := (Nat.le_log2 (by decide)).2 (by decide)
  have y : Nat.log2 67<7 := (Nat.log2_lt (by decide)).2 (by decide)
  simp only [delay,block,Word.width,Word.code,List.length_cons,List.length_append,
    List.length_ofFn,number_length]
  exact ⟨trivial,by omega⟩

theorem exposed (a n : Nat) (w : Word) (i : Nat) :
    tape a n w (67*↑n+↑i)=w.bit i := by
  rw [tape,between,if_neg (by omega),delay,Word.bit,Word.lookup]
  simp only [block,Word.width,List.length_ofFn]
  rw [if_neg (by omega),show (67*↑n+↑i:Int).toNat-n*67=i by omega]
  rfl

theorem start (a n : Nat) (w : Word) :
    ribbon a (tape a n w) (67*↑n) := by
  intro k i l
  let z := (67*↑n-67*↑k-67+↑i:Int)
  change tape a n w z=_
  rw [tape,between]
  by_cases h : z<0
  · rw [if_pos h,phase]
    congr 1
    unfold z at *
    omega
  rw [if_neg h,delay,Word.bit,Word.lookup]
  simp only [block,Word.width,List.length_ofFn]
  have d : z.toNat<n*67 := by unfold z at *;omega
  rw [if_pos d,Word.lookup,Word.width,List.length_ofFn,if_pos d,Word.lookup,
    show z.toNat%67=i by unfold z at *;omega]
  simp only [List.getElem?_ofFn,dif_pos l,Option.getD_some]

/-- The first 67n cells are a repeated block. Arbitrarily many more
blocks or data bits can be appended without changing any of these reads. -/
theorem unreachable {a : Nat} (p : test a) (n : Nat) (u v : Word)
    (t : Nat) (j : Int) (l : j+↑(t%8)<67*↑n) :
    run (tape a n u) t (j-↑(t/8))=run (tape a n v) t (j-↑(t/8)) := by
  have z := isolation p (start a n u) (start a n v) (t/8) (t%8) (j-↑(t/8)) (by omega)
  rw [show 8*(t/8)+t%8=t by omega] at z
  exact z

theorem fixed_readers {a : Nat} (p : test a) (n : Nat) (h : 0<n)
    (u v : Word) (t : Nat) (j : Int) (l : j<60) :
    run (tape a n u) t (j-↑(t/8))=run (tape a n v) t (j-↑(t/8)) :=
  unreachable p n u v t j (by omega)

end Rule30.Succinct.West.Barrier
