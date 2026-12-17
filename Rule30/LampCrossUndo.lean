import Rule30.LampCrossBlock

/-!
Reconstruct the entire positive word from a later moving suffix,
with no calibration and no outside information about the old row.
On the positive half-line the word has finite support.
-/
namespace Rule30.Quick.LampCross
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def east (x : Nat) := x ^^^ ((x >>> 1) ||| (x >>> 2))
def invert (y : Nat) := Watched.peel (y <<< 1) (y.log2+1)

def image (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => east (image x n)

def recover : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => recover n (invert x)

def Holds (u : Row) (j : Int) (x : Nat) := ∀ i : Nat, u (j+↑i)=x.testBit i

def old (z : Nat) := recover 560 (z >>> 560)

variable {x y z d : Nat} {j : Int} {u : Row}

theorem eastBit (x i : Nat) :
    (east x).testBit i=localRule (x.testBit i) (x.testBit (i+1)) (x.testBit (i+2)) := by
  simp only [east,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
    show 1+i=i+1 by omega,show 2+i=i+2 by omega,localRule]

theorem limit (x : Nat) : Watched.Short x ((east x).log2+1) := by
  have p (n i : Nat) (l : i≥(east x).log2+1) (r : x.log2+1≤i+n) : x.testBit i=false := by
    induction n generalizing i with
    | zero => exact Watched.short x i (by omega)
    | succ n ih =>
      have k := Watched.short (east x) i l
      rw [eastBit,ih (i+1) (by omega) (by omega),ih (i+2) (by omega) (by omega)] at k
      simpa [localRule] using k
  exact fun i l => p (x.log2+1) i l (by omega)

theorem inverse (x : Nat) : invert (east x)=x := by
  have a : Watched.Copy (east x <<< 1) (Watched.tick false x) := by
    intro i
    simp [Nat.testBit_shiftLeft,eastBit,Watched.tick_next]
  exact Watched.peel_sound a (limit x)

theorem recover_image (x d : Nat) : recover d (image x d)=x := by
  induction d with
  | zero => rfl
  | succ n ih => rw [recover,image,inverse,ih]

theorem Holds.shift (p : Holds u j x) (d : Nat) : Holds (run u d) (j+↑d) (image x d) := by
  induction d with
  | zero => simpa [image,run] using p
  | succ n ih =>
    intro i
    rw [run,step,show j+↑(n+1:Nat)+↑i-1=j+↑n+↑i by omega,
      show j+↑(n+1:Nat)+↑i+1=j+↑n+↑(i+2:Nat) by omega,
      show j+↑(n+1:Nat)+↑i=j+↑n+↑(i+1:Nat) by omega,
      ih,ih,ih,image,eastBit]

theorem Holds.positive (x : Nat) : Holds (row x) 1 x := right 0 x

theorem Holds.data (h : Holds (row z) (1+↑d) y) : z >>> d=y := by
  apply Nat.eq_of_testBit_eq
  intro i
  have k := h i
  rw [show (1:Int)+↑d+↑i=1+↑(d+i:Nat) by omega,row,right] at k
  rw [Nat.testBit_shiftRight]
  exact k

theorem Holds.restore (p : Holds u 1 x) (a : run u d=row z) :
    recover d (z >>> d)=x := by
  have r := p.shift d
  rw [a] at r
  rw [r.data,recover_image]

theorem copySuffix (x n : Nat) (b : Bool) (l : 7≤n) (r : n≤560) :
    Holds (copy (row x) n b) (1+↑(560:Nat)) (image x 560) := by
  have e := (Holds.positive x).shift n
  have q : Holds (flip (run (row x) n) 7 b) (1+↑n) (image x n) := by
    intro i
    have z : (1:Int)+↑n+↑i≠7 := by omega
    cases b <;> simp [flip,LampLoop.alter,z,e i]
  have u := q.shift (560-n)
  have v := e.shift (560-n)
  rw [←run_add,show n+(560-n)=560 by omega,
    show (1:Int)+↑n+↑(560-n:Nat)=1+↑(560:Nat) by omega] at v
  have g : image (image x n) (560-n)=image x 560 := by
    apply Nat.eq_of_testBit_eq
    intro i
    exact (v i).symm.trans (((Holds.positive x).shift 560) i)
  rw [g,show (1:Int)+↑n+↑(560-n:Nat)=1+↑(560:Nat) by omega] at u
  exact u

/-- The starting word is recovered from sites 561 onward alone.
No switching history or timing information enters this decoder. -/
theorem previous (h : Ready x) (b : Bool) : old (block x b)=x := by
  have c := within h
  have r := copySuffix x (arrivalTick x) b (by omega) (by omega)
  rw [physical h] at r
  rw [old,r.data,recover_image]

end Rule30.Quick.LampCross
