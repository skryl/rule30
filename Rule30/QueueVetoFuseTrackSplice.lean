import Rule30.QueueVetoFuseTrackReverseResult

/-! A compact inverse check. A final literal 010 fixes the preceding
input high. To its west, a candidate predecessor agreeing after a
single forward step must equal the actual row. -/
namespace Rule30.QueueVeto.FuseTrack.Splice
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option Elab.async false

def pack (a n b : Nat) := (a%2^n) ||| (b <<< n)

theorem left {a n b i : Nat} (l : i<n) :
    (pack a n b).testBit i=a.testBit i := by
  rw [pack,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
    decide_eq_true l,decide_eq_false (by omega : ¬ i≥n)]
  simp

theorem right {a n b i : Nat} (l : n≤i) :
    (pack a n b).testBit i=b.testBit (i-n) := by
  rw [pack,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
    decide_eq_true l,decide_eq_false (by omega : ¬ i<n)]
  simp

def triple := pack pattern 143 (pack pattern 143 pattern)
def cover (p : Int) := triple >>> (p%143).toNat

private theorem stock : ∀ i : Fin 429,
    triple.testBit i.val=bit i.val := by decide +kernel

theorem read (p : Int) (i : Nat) (l : i<286) :
    (cover p).testBit i=bit (p+↑i) := by
  rw [cover,Nat.testBit_shiftRight,stock ⟨_,by omega⟩]
  exact same (by dsimp;omega)

def drive (x : Nat) := x ^^^ ((x >>> 1) ||| (x >>> 2))

theorem eval (x i : Nat) :
    (drive x).testBit i=localRule (x.testBit i) (x.testBit (i+1)) (x.testBit (i+2)) := by
  rw [drive,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    Nat.add_comm 1,Nat.add_comm 2]
  rfl

def Match (x : Row) (a : Int) (n w : Nat) :=
  ∀ i : Nat,i<n → x (a+↑i)=w.testBit i

variable {x : Row} {a : Int} {n w z : Nat}

theorem force (x : Row) (j : Int)
    (b : step x (j+1)=false) (c : step x (j+2)=true)
    (d : step x (j+3)=false) : x j=true := by
  rw [step,show j+1-1=j by omega,show j+1+1=j+2 by omega] at b
  rw [step,show j+2-1=j+1 by omega,show j+2+1=j+3 by omega] at c
  rw [step,show j+3-1=j+2 by omega,show j+3+1=j+4 by omega] at d
  exact (show ∀ p q r s t, localRule p q r=false → localRule q r s=true →
    localRule r s t=false → p=true by decide) _ _ _ _ _ b c d

theorem matchBack (h : Match (step x) (a+1) (n+3) w)
    (e : w.testBit n=false ∧ w.testBit (n+1)=true ∧ w.testBit (n+2)=false)
    (f : z.testBit n=true) (g : drive z%2^n=w%2^n) :
    Match x a (n+1) z := by
  have hi : x (a+↑n)=true := by
    apply force
    · rw [show a+↑n+1=a+1+↑n by omega,h _ (by omega)];exact e.1
    · rw [show a+↑n+2=a+1+↑(n+1:Nat) by omega,h _ (by omega)];exact e.2.1
    rw [show a+↑n+3=a+1+↑(n+2:Nat) by omega,h _ (by omega)];exact e.2.2
  let rec u (i : Nat) (l : i≤n) : x (a+↑i)=z.testBit i := by
    by_cases b : i=n
    · rw [b,hi,f]
    have p := congrArg (fun y : Nat => y.testBit i) g
    dsimp only at p
    have r : i<n := by omega
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true r,
      Bool.true_and,Bool.true_and,eval,←h i (by omega),step,
      show a+1+↑i-1=a+↑i by omega,show a+1+↑i=a+↑(i+1:Nat) by omega,
      show a+↑(i+1:Nat)+1=a+↑(i+2:Nat) by omega,u (i+1) (by omega)] at p
    by_cases v : i+2≤n
    · rw [u (i+2) v] at p
      exact (show ∀ a b c d : Bool,localRule a b c=localRule d b c → d=a by decide)
        _ _ _ _ p
    rw [show i+1=n by omega,f] at p
    exact (show ∀ a b c d : Bool,localRule a true b=localRule c true d → c=a by decide)
      _ _ _ _ p
  termination_by n-i
  decreasing_by all_goals omega
  exact fun i l => u i (by omega)

end Rule30.QueueVeto.FuseTrack.Splice
