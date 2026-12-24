import Rule30.CouplerStripeHaloMarks

/-! The count launch with two independent cells in its trailer. The
physical exterior on both sides is the same alternating row. The last
high always falls on a low of that row. -/
namespace Rule30.WriteChain.Halo
open Strip
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Launch
open Center.Reverse (word)

def fill (v : Word) := v++List.replicate (v.length%2) false
def guard (q : Bool) (v : Word) := q::zeros 31 (fill v)
def patch (m : Nat) (b q : Bool) (v : Word) := input m b (guard q v)
def endpoint (m : Nat) (v : Word) := 57+12*m+v.length+v.length%2

def field (m : Nat) (b q : Bool) (v : Word) : Row := fun j =>
  if j≤↑(endpoint m v) then seed (patch m b q v) j else stripe j

private theorem bulk (n : Nat) (w : Word) :
    (copies block0 n w).length=6*n+w.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp only [copies,block0,List.length_cons,ih];omega

theorem size (m : Nat) (b q : Bool) (v : Word) :
    (patch m b q v).length=endpoint m v := by
  simp only [patch,input,west0,List.length_cons,bulk,east0,guard,zerosLength,
    List.length_append,fill,List.length_replicate,List.length_nil,endpoint]
  omega

theorem near (m : Nat) (b q : Bool) (v : Word) :
    Near (field m b q v) (seed (patch m b q v)) (endpoint m v) :=
  fun _ l => if_pos l

private theorem copied {x y : Row} {n : Int} (h : Near x y n)
    (j : Int) (k : Nat) (l : j+↑k≤n+1) : word x j k=word y j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [word,word,h j (by omega),ih _ (by omega)]

private theorem last {w : Word} (h : Final true w) (p : 0<w.length) :
    seed w w.length=true := by
  cases w with
  | nil => contradiction
  | cons a w =>
    rw [seed,if_neg (by simp),show (↑(a::w).length-1:Int).toNat=w.length by
      rw [List.length_cons];omega]
    exact Final.last (show Final a w from h)

theorem start (m : Nat) (b q : Bool) (v : Word) :
    Start (field m b q v) (endpoint m v) := by
  have a : Root (patch m b q v) := stamped _ _ _
  have l : 10≤endpoint m v := by unfold endpoint;omega
  have h := near m b q v
  refine ⟨⟨?_,?_⟩,alternating,by decide,?_,?_⟩
  · have z := last a.2.1 (by rw [size];omega)
    rw [size] at z
    rw [h _ (by omega),z,stripe]
    simp [endpoint] <;> omega
  · intro i p
    exact if_neg (by omega)
  · intro i p
    exact (h _ (by omega)).trans (a.2.2.1.2.2.1 i p)
  rw [copied h 1 10 (by omega)]
  exact a.2.2.1.2.2.2

private theorem past (n : Nat) (w : Word) (j : Nat) :
    atBit (copies block0 n w) (6*n+j)=atBit w j := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies,show 6*(n+1)+j=6*n+j+6 by omega]
    exact ih

theorem pins (m : Nat) (b q : Bool) (v : Word) :
    field m b q v (22+12*↑m)=b ∧ field m b q v (25+12*↑m)=q := by
  have h := near m b q v
  have p (i : Nat) (l : i≤14) :
      field m b q v (11+12*↑m+↑i)=atBit (east0 b (guard q v)) i := by
    rw [h _ (by unfold endpoint;omega),seed,if_neg (by omega),
      show (11+12*↑m+↑i-1:Int).toNat=6*(2*m)+i+10 by omega]
    exact past (2*m) _ i
  rw [show (22:Int)+12*↑m=11+12*↑m+↑(11:Nat) by omega,
      show (25:Int)+12*↑m=11+12*↑m+↑(14:Nat) by omega,p _ (by decide),p _ (by decide)]
  exact ⟨rfl,rfl⟩

end Rule30.WriteChain.Halo
