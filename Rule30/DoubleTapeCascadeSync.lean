import Rule30.DoubleTapeCascadeEther

/-! A synchronization window on the periodic tail. A target triple
010 forces the low predecessor cell to one and hence fixes the
inverse below it. There is such a triple at each of eight phases. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
open Ruler

def syncBase (j : Int) (n : Nat) := j-4304-4064*n

def Agree (x y : Row) (b : Int) (w : Nat) :=
  ∀ i, b≤i → i<b+w → x i=y i

def Peak (x : Row) (i : Int) := x i=false ∧ x (i+1)=true ∧ x (i+2)=false

variable {x y : Row} {b i j : Int} {n : Nat}

theorem Peak.pin (p : Peak (frame x 1) i) : x i=true := by
  obtain ⟨a,b,c⟩ := p
  rw [tick] at a
  rw [tick,show i+1+1=i+2 by omega,show i+1+2=i+3 by omega] at b
  rw [tick,show i+2+1=i+3 by omega,show i+2+2=i+4 by omega] at c
  exact (show ∀ r s u v w : Bool, (r ^^ (s || u))=false →
    (s ^^ (u || v))=true → (u ^^ (v || w))=false → r=true by decide)
    _ _ _ _ _ a b c

private theorem reverseOne {m k : Nat} (eq : Agree (frame x 1) (frame y 1) b m)
    (p : Peak (frame y 1) i) (lo : b+↑k≤i) (hi : i+2<b+m) :
    Agree x y b k := by
  have other : Peak (frame x 1) i := by
    rw [Peak,eq i (by omega) (by omega),eq (i+1) (by omega) (by omega),
      eq (i+2) (by omega) (by omega)]
    exact p
  have go (d : Nat) (r : Int) (left : b≤r) (right : r≤i) (reach : i≤r+d) : x r=y r := by
    induction d generalizing r with
    | zero =>
      rw [show r=i by omega,other.pin,p.pin]
    | succ d ih =>
      by_cases e : r=i
      · rw [e,other.pin,p.pin]
      have same : (x (r+1) || x (r+2))=(y (r+1) || y (r+2)) := by
        by_cases e1 : r+1=i
        · rw [e1,other.pin,p.pin,Bool.true_or,Bool.true_or]
        rw [ih (r+1) (by omega) (by omega) (by omega),
          ih (r+2) (by omega) (by omega) (by omega)]
      have a := eq r left (by omega)
      rw [tick,tick,same] at a
      exact (show ∀ r s t : Bool, (r ^^ t)=(s ^^ t) → r=s by decide) _ _ _ a
  exact fun r left right => go m r left (by omega) (by omega)

private def spot : Nat → Nat
  | 0 => 36
  | 1 => 74
  | 2 => 124
  | 3 => 130
  | 4 => 165
  | 5 => 203
  | 6 => 227
  | _ => 257

private theorem table (t : Fin 8) :
    let i := spot t.val
    let w := evolve key (t.val+1)
    32*(t.val+1)≤i ∧ i+2<32*(t.val+2) ∧
      w.testBit i=false ∧ w.testBit (i+1)=true ∧ w.testBit (i+2)=false := by
  decide +revert

private theorem syncTriple (j : Int) (n t : Nat) (lt : t<8) :
    ∃ i, syncBase j n+↑(32*(t+1):Nat)≤i ∧
      i+2<syncBase j n+↑(32*(t+2):Nat) ∧ Peak (frame (profile j) (t+1)) i := by
  have eq (i : Nat) (hi : i<320) : profile j (syncBase j n+i)=key.testBit i := by
    rw [profile,ether.periodic _ (by unfold syncBase;omega),
      show ((syncBase j n+↑i-j+4304)%4064).toNat=i by unfold syncBase;omega]
  obtain ⟨lo,hi,a,c,d⟩ := table ⟨t,lt⟩
  dsimp only at lo hi a c d
  refine ⟨syncBase j n+↑(spot t),by omega,by omega,?_⟩
  rw [Peak,show syncBase j n+↑(spot t)+1=syncBase j n+↑(spot t+1:Nat) by omega,
    show syncBase j n+↑(spot t)+2=syncBase j n+↑(spot t+2:Nat) by omega,
    keyRead eq _ _ (by omega),keyRead eq _ _ (by omega),keyRead eq _ _ (by omega)]
  exact ⟨a,c,d⟩

theorem synchronized (eq : Agree (frame x 8) (frame (profile j) 8) (syncBase j n) 288) :
    Agree x (profile j) (syncBase j n) 32 := by
  have down (d t : Nat) (total : d+t=8) :
      Agree (frame x t) (frame (profile j) t) (syncBase j n) (32*(t+1)) := by
    induction d generalizing t with
    | zero =>
      rw [show t=8 by omega]
      exact eq
    | succ d ih =>
      obtain ⟨i,lo,hi,p⟩ := syncTriple j n t (by omega)
      have e := ih (t+1) (by omega)
      rw [add,add] at e
      rw [add] at p
      exact reverseOne e p lo hi
  simpa only [Ruler.origin] using down 8 0 (by decide)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
