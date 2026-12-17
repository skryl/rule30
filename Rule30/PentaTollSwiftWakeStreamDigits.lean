import Rule30.PentaTollSwiftWakeStreamSource

/-!
The first differing slot after 2^i pairs of batches is a raw
digit at every depth. Its position depends on the finite seed.
A uniform width bound depends only on the number of initial cells
and the desired depth. No clock data or future bits are loaded.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Batch
open Transit.Front (Rays)
open Center (Edge)
set_option Elab.async false
set_option maxHeartbeats 1900000

def Digits (x : Row) (r : Nat → Int) := Rays x 1 r ∧ r 1=0
def offset (r : Nat → Int) (i : Nat) := (-r (i+1)).toNat
def width (w : List Bool) (i : Nat) := w.length+2^(i+1)
def raw (x : Row) (n m k : Nat) := bit x n (2*m) k

variable {x : Row} {r : Nat → Int} {i j : Nat}

theorem front (v : Mark x) : Rightmost (Ruler.frame x 2) x 0 := by
  refine ⟨?_,strict v.back v⟩
  rw [v.parallel.1]
  simp

theorem Digits.position (h : Digits x r) (i : Nat) :
    -(↑(offset r i):Int)=r (i+1) := by
  have a := h.2
  by_cases e : i=0
  · simp [offset,e,a]
  have l := h.1.earlier (show 1<i+1 by omega)
  unfold offset
  omega

theorem Digits.ordered (h : Digits x r) (l : i<j) : offset r i<offset r j := by
  have g := h.1.earlier (show i+1<j+1 by omega)
  have a := h.position i
  have b := h.position j
  omega

theorem Digits.bound {a : Int} (h : Digits x r) (e : Edge x a) (i : Nat) :
    a-2*↑(2^(i+1):Nat)≤r (i+1) := by
  let t := 2^(i+1)
  have b : Ruler.frame x t (a-2*↑t)=true := by
    rw [Ruler.frame,show a-2*↑t+↑t=a-↑t by omega,(e.after _).1]
  have g := h.1 (i+1)
  rw [Nat.one_mul] at g
  apply Int.le_of_not_gt
  intro l
  have v := g.2 _ l
  have u : 0<t := Nat.two_pow_pos _
  rw [b,e.2 _ (by change a-2*↑t<a;omega)] at v
  contradiction

theorem digits (w : List Bool) :
    ∃ r,Digits (row w) r ∧ ∀ i j,i<j → offset r i<width w j := by
  obtain ⟨a,e,_⟩ := leftmost w
  have left : -(↑w.length:Int)<a := by
    apply Int.lt_of_not_ge
    intro u
    have z := finite w a (.inl u)
    rw [e.1] at z
    contradiction
  obtain ⟨r,h,_⟩ := Transit.Front.finite e (mark w).2.2.2 1 (by decide)
  have v : Digits (row w) r := ⟨h,(h 1).unique (front (mark w))⟩
  refine ⟨r,v,fun i j l => ?_⟩
  have u := v.bound e i
  have p := v.position i
  have b := Nat.pow_le_pow_right (show 2>0 by decide) (show i+1+1≤j+1 by omega)
  rw [Nat.pow_succ 2 (i+1)] at b
  unfold width
  omega

theorem Digits.shift (h : Digits x r) (n m i k : Nat) :
    Rightmost (Ruler.frame x (date n (2*(m+2^i)) k))
      (Ruler.frame x (date n (2*m) k)) (r (i+1)) := by
  have g := Wake.odd (h.1 (i+1)) (lag n/2)
  have p := (short n).2.2.2
  rw [Nat.one_mul,show 2*(lag n/2)+1=lag n by omega] at g
  have s : date n (2*(m+2^i)) k=lag n*2^(i+1)+date n (2*m) k := by
    rw [date,date,site,site,Nat.mul_add,Nat.mul_add,Nat.pow_succ,Nat.mul_comm (2^i) 2]
    omega
  rw [s,Ruler.add]
  exact Ruler.front g _

theorem Digits.flip (h : Digits x r) (n m i : Nat) :
    raw x n (m+2^i) (offset r i)=(!raw x n m (offset r i)) := by
  rw [raw,raw,bit,bit,frame,frame,h.position]
  exact (show ∀ a b : Bool,a≠b → a=(!b) by decide) _ _ (h.shift n m i _).1

theorem Digits.intact (h : Digits x r) (n m i : Nat) {k : Nat} (l : k<offset r i) :
    raw x n (m+2^i) k=raw x n m k := by
  rw [raw,raw,bit,bit,frame,frame]
  exact (h.shift n m i k).2 _ (by have := h.position i;omega)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Batch
