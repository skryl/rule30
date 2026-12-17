import Rule30.GridProductSplit

/-!
Allow any summary of a finished prefix and give a decoder complete
access to the remaining data, the clock, and the cut position. Even
this is insufficient with a fixed finite number of summary values.
-/
namespace Rule30.Grid.Product.Memory
open Wire (Digits)
open Wire.Peres (Data)
open Wire.Stream (install beginTime)
open Transit.Integrals (cube cube_xor pascal)
variable {σ : Type}

/-- At a cut after k, observe site 1+r once every two ticks, starting
when position k has first arrived. This is a finite experiment.
Outside the addresses used by this cone the tape is blank. -/
def observed (m : Nat) (p : Data) (r k s : Nat) (x y : Digits) : Bool :=
  run (install m p (join (k+2*s) (join k x y) (fun _ => false)))
    (beginTime m+k+1+r+2*s) (1+↑r)

theorem exact_read (m : Nat) (p : Data) (r k s : Nat) (x y : Digits) :
    observed m p r k s x y=run (install m p (join k x y)) (beginTime m+k+1+r+2*s) (1+↑r) := by
  have e : Same (join (k+2*s) (join k x y) (fun _ => false)) (join k x y) (k+2*s+1) :=
    fun i l => if_pos (by omega)
  exact light_cone (fun i l _ => initial_prefix m p e _ (by omega))

/-- No resource bounds on either function. At a given date, the only
information about x that reaches the decoder is the value of store x.
Only the first k+1 digits of x are used by the physical experiment. -/
def Correct (m : Nat) (p : Data) (r k s : Nat) (store : Digits → σ)
    (decode : σ → Nat → Digits → Bool) : Prop :=
  ∀ x y, decode (store x) s y=observed m p r k s x y

def test (store : Digits → σ) (d i : Nat) (x : Digits) (v : σ → Bool) :=
  cube (d+2) i (fun y =>
    v (store (letters y d false false)) ^^ v (store (letters y d true false)) ^^
    v (store (letters y d false true)) ^^ v (store (letters y d true true))) x

def vector (decode : σ → Nat → Digits → Bool) (k s : Nat) (x : Digits) (q : σ) :=
  cube k s (decode q s) x

theorem linear (store : Digits → σ) (d i : Nat) (x : Digits) :
    Rank.Linear (test store d i x) := by
  intro u v
  rw [test,test,test,←cube_xor]
  apply congrArg (fun f => cube (d+2) i f x)
  funext y
  exact (show ∀ a b c d e f g h : Bool,
    ((a ^^ b) ^^ (c ^^ d) ^^ (e ^^ f) ^^ (g ^^ h))=
    ((a ^^ c ^^ e ^^ g) ^^ (b ^^ d ^^ f ^^ h)) by decide) _ _ _ _ _ _ _ _

def readAt (m : Nat) (p : Data) (r d n : Nat) (a b : Bool) (w : Digits) :=
  run (install m p (letters w d a b)) n (1+↑r)

def sumAt (m : Nat) (p : Data) (r d n : Nat) (w : Digits) :=
  readAt m p r d n false false w ^^ readAt m p r d n true false w ^^
  readAt m p r d n false true w ^^ readAt m p r d n true true w

theorem absoluteAt (m : Nat) (p : Data) (r d s n : Nat)
    (e : n=beginTime m+d+2*s+3+r) (w : Digits) :
    cube (d+2) s (sumAt m p r d n) w=pascal (s+1) n := by
  have q := signature (direct m p d) s n w
  have f : response (literalFamily m p d) n (level s)=sumAt m p r d n := by
    funext u
    simp only [response,mixed,Ruler.frame,literalFamily,equivariant,sumAt,readAt,
      show level s+↑n+shift m d=1+↑r by unfold level shift;omega]
  rwa [full,f] at q

theorem parity {m r k s : Nat} {p : Data} {store : Digits → σ}
    {decode : σ → Nat → Digits → Bool} (h : Correct m p r k s store decode)
    (d i : Nat) (x : Digits) (e : k=d+2+2*i) :
    test store d i x (vector decode k s x)=pascal (i+s+1) (beginTime m+k+1+r+2*s) := by
  let n := beginTime m+k+1+r+2*s
  have read (a b : Bool) (y : Digits) :
      decode (store (letters y d a b)) s=
        fun z => readAt m p r d n a b (join k y z) := by
    funext z
    rw [h,exact_read,joinedLetters _ _ _ _ _ _ (by omega)]
    rfl
  rw [←absoluteAt m p r d (i+s) _ (by omega) x,←separate (d+2) i s k _ x e]
  simp only [test,vector,read,sumAt,cube_xor,n]

end Rule30.Grid.Product.Memory
