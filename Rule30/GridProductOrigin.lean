import Rule30.GridProductDepth
import Rule30.TransitSignature

/-!
The two literal controls of the original nonlinear gate still have
joint effects with arbitrarily many later data digits, all on the
same fixed column. No assignments inside the evolution are used.
-/
namespace Rule30.Grid.Product.Origin
open Wire (Digits)
open Wire.Peres (index)
open Wire.Beat (load clock)
open Transit.Integrals (cube pascal)

def tape (m : Nat) (a b : Bool) (z : Digits) :=
  Wire.Peres.put m ⟨a,b,z 0⟩ (fun k => z (k+1))

def base (m : Nat) : Int := -↑(index m+3)
def source (m : Nat) : Family := fun a b z => translate (load (tape m a b z)) (base m)

theorem middle (m : Nat) (a b : Bool) (z : Digits) :
    source m a b z 2=(clock 0 (2+base m) ^^ a) ∧
    source m a b z 1=(clock 0 (1+base m) ^^ b) := by
  have h : Wire.Peres.Packet (tape m a b z) m ⟨a,b,z 0⟩ := (Wire.Peres.literal _ _ _).1
  unfold source translate
  rw [show 2+base m= -↑(index m+1) by unfold base;omega,
    show 1+base m= -↑(index m+2) by unfold base;omega,
    Wire.Beat.literal,Wire.Beat.literal,h.b,h.c]
  exact ⟨rfl,rfl⟩

theorem lower (m : Nat) (a b : Bool) (z : Digits) (i : Int) (l : i≤0) :
    source m a b z i=(clock 0 (i+base m) ^^ z (-i).toNat) := by
  let n := (-i).toNat
  have f : tape m a b z (index m+3+n)=z n := by
    cases n with
    | zero =>
      have h : Wire.Peres.Packet (tape m a b z) m ⟨a,b,z 0⟩ := (Wire.Peres.literal _ _ _).1
      exact h.d
    | succ n =>
      rw [show index m+3+(n+1)=index m+4+n by omega,tape,(Wire.Peres.literal _ _ _).2]
  unfold source translate
  rw [show i+base m= -↑(index m+3+n) by unfold base n;omega,Wire.Beat.literal,f]

theorem upper (m : Nat) (a b c d : Bool) (z w : Digits)
    (i : Int) (l : 2<i) : source m a b z i=source m c d w i := by
  have e : (-(i+base m)).toNat≤index m := by unfold base;omega
  unfold source translate load tape Wire.Peres.put
  dsimp only
  by_cases g : (-(i+base m)).toNat=index m
  · simp [g]
  simp [show (-(i+base m)).toNat<index m by omega]

theorem inputs (m : Nat) : Inputs (source m) 0 := by
  constructor
  · intro w
    have l (b : Bool) : Rightmost (source m false b w) (source m true b w) 2 := by
      constructor
      · rw [(middle _ _ _ _).1,(middle _ _ _ _).1]
        simp
      exact upper _ _ _ _ _ _ _
    have r (a : Bool) : Rightmost (source m a false w) (source m a true w) 1 := by
      constructor
      · rw [(middle _ _ _ _).2,(middle _ _ _ _).2]
        simp
      intro i u
      by_cases e : i=2
      · rw [e,(middle _ _ _ _).1,(middle _ _ _ _).1]
      exact upper _ _ _ _ _ _ _ _ (by omega)
    exact ⟨l _,l _,r _,r _⟩
  · intro w i g
    rw [mixed,lower _ _ _ _ _ g,lower _ _ _ _ _ g,lower _ _ _ _ _ g,lower _ _ _ _ _ g]
    simp
  intro a b w s
  let i := level (s+1)+1
  have g : (-i).toNat=0+2*s+1 := by unfold i level;omega
  change Rightmost _ _ i
  constructor
  · rw [lower _ _ _ _ i (by unfold i level;omega),
      lower _ _ _ _ i (by unfold i level;omega),g]
    simp [Transit.Integrals.flip]
  intro j u
  by_cases e : j≤0
  · rw [lower _ _ _ _ j e,lower _ _ _ _ j e,Transit.Integrals.flip,if_neg (by omega)]
  by_cases d : j=1
  · rw [d,(middle _ _ _ _).2,(middle _ _ _ _).2]
  by_cases d : j=2
  · rw [d,(middle _ _ _ _).1,(middle _ _ _ _).1]
  exact upper _ _ _ _ _ _ _ _ (by omega)

def measurement (m s : Nat) (a b : Bool) (z : Digits) :=
  run (load (tape m a b z)) (index m+4+2*s) 1

def contrast (m s : Nat) (z : Digits) :=
  measurement m s false false z ^^ measurement m s true false z ^^
  measurement m s false true z ^^ measurement m s true true z

theorem begins (m : Nat) (a b : Bool) (z : Digits) :
    measurement m 0 a b z=(z 0 ^^ (a && b)) :=
  (Wire.Peres.written (Wire.Peres.literal _ _ _).1).2.2.2.1

theorem measured (m s : Nat) (z : Digits) :
    cube 0 s (contrast m s) z=pascal (s+1) (index m+4+2*s) := by
  let t := index m+4+2*s
  have g := signature (inputs m) s t z
  have p : response (source m) t (level s)=contrast m s := by
    funext w
    simp only [response,mixed,Ruler.frame,source,equivariant,contrast,measurement,
      show level s+↑t+base m=1 by unfold t level base;omega]
    rfl
  rwa [full,p] at g

theorem diagonal (n : Nat) : pascal n n=true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pascal,Transit.Integrals.earlier (by omega),Bool.false_xor,ih]

/-- For each permitted h, the original two controls and the next s
odd-numbered digits of z have nonzero mixed difference after s
two-tick updates, where s = 2^h - index m - 3. -/
theorem long (m h : Nat) (z : Digits) (l : index m+3≤2^h) :
    let s := 2^h-index m-3
    cube 0 s (contrast m s) z=true := by
  let s := 2^h-index m-3
  have e : s+1<2^h := by unfold s;omega
  have d : index m+4+2*s=2^h+(s+1) := by unfold s;omega
  change cube 0 s (contrast m s) z=true
  rw [measured,d,Controlled.Exact.pascal_mod e,Nat.add_mod_left,Nat.mod_eq_of_lt e,diagonal]

end Rule30.Grid.Product.Origin
