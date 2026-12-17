import Rule30.GridWireStream

/-!
The usable tape is not exhausted by its passage through the fixed
site. On a frame moving one cell east each tick every finite prefix
returns unmodified. Its three-cell nonlinear gate operates again
at each such return. The fixed site and the returning tape refer to
one orbit.
-/
namespace Rule30.Grid.Wire.Store
open Peres (Data Packet index raw gate)
open Beat (load clock)
open Register (Four)
open Five (Six)
open Ruler (frame)

def lower (m n : Nat) : Int := -↑(index m)-5-↑n
def span (n : Nat) := 224*2^n

theorem cells {x y : Row} {r : Int} (e : Five.read x r=Five.read y r)
    (i : Int) (l : r-5≤i) (u : i≤r) : x i=y i := by
  rcases show i=r ∨ i=r-1 ∨ i=r-2 ∨ i=r-3 ∨ i=r-4 ∨ i=r-5 by omega with
      a|a|a|a|a|a <;> rw [a]
  · exact congrArg Four.marker (congrArg Six.field e)
  · exact congrArg Four.a (congrArg Six.field e)
  · exact congrArg Four.b (congrArg Six.field e)
  · exact congrArg Four.c (congrArg Six.field e)
  · exact congrArg Six.e e
  exact congrArg Six.f e

theorem returns {w : Digits} {m : Nat} {p : Data} (h : Packet w m p) :
    ∀ i≥(-↑(index m):Int)-5,frame (load w) 224 i=load w i := by
  let a : Five.Tape := ⟨p,w (index m+4),w (index m+5)⟩
  have g : Five.Packet w m a := ⟨h,rfl,rfl⟩
  have z := Five.repeated g 8
  have q : Five.turns a 8=a := by
    rw [show 8=4*2 from rfl,Five.phase]
    simp [Five.adjust]
  rw [q,←Five.encoded g] at z
  let r := (-↑(index m):Int)
  have e : Five.read (frame (load w) 224) r=Five.read (load w) r := by
    rw [show Five.read (frame (load w) 224) r=Five.read (run (load w) 224) (r+224) by
      simp only [Five.read,Register.read,Ruler.frame,show (↑(224:Nat):Int)=224 from rfl,
        show r-1+224=r+224-1 by omega,show r-2+224=r+224-2 by omega,
        show r-3+224=r+224-3 by omega,show r-4+224=r+224-4 by omega,
        show r-5+224=r+224-5 by omega]]
    exact z
  intro i l
  by_cases u : r<i
  · rw [Ruler.frame,(Beat.front h.first _).2 _ (by unfold r at u;omega),(Beat.head h.first).2 _ u,
      clock,clock,show ((i+↑(224:Nat))%7).toNat=(i%7).toNat by omega]
  change r-5≤i at l
  exact cells e i l (by omega)

theorem extended {w : Digits} {m : Nat} {p : Data} (h : Packet w m p) (n : Nat) :
    ∀ i≥lower m n,frame (load w) (span n) i=load w i := by
  induction n with
  | zero =>
    rw [span,lower,Nat.pow_zero,Nat.mul_one,Int.natCast_zero,Int.sub_zero]
    exact returns h
  | succ n ih =>
    intro i l
    have f := DelayWord.Ladder.toggle (z:=frame (load w) (span n)) (u:=load w) (j:=i)
      (fun j b => ih _ (by unfold lower at *;omega)) (span n)
    rw [Bool.xor_self,Bool.false_xor] at f
    rw [show span (n+1)=span n+span n by
      rw [span,span,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two],Ruler.add,f]

theorem storage {w : Digits} {m : Nat} {p : Data} (h : Packet w m p) (n k : Nat) :
    ∀ i≥lower m n,frame (load w) (span n*k) i=load w i := by
  induction k with
  | zero => intro i _;rw [Nat.mul_zero,Ruler.origin]
  | succ k ih =>
    intro i l
    rw [Nat.mul_succ,Ruler.add,Ruler.same ih _ _ l,extended h _ _ l]

/-- The same recovered register supplies both nonlinear gates. The
tape depth n only labels dates in the proof and is absent from the row. -/
theorem reuse {w : Digits} {m : Nat} {p : Data} (h : Packet w m p) (n k : Nat) :
    let y := frame (load w) (span n*k)
    let r := (-↑(index m):Int)
    (∀ i≥lower m n,y i=load w i) ∧
    Register.read (run y 9) (r+9)=raw (gate p) ∧
    Register.read (run y 56) (r+56)=raw (gate (gate p)) := by
  let y := frame (load w) (span n*k)
  let r := (-↑(index m):Int)
  have f : ∀ i≥lower m n,y i=load w i := storage h n k
  have g : Register.above y r 0 := by
    intro i l
    rw [f _ (by unfold lower;unfold r at l;omega)]
    exact (Beat.head h.first).2 _ l
  have a : Register.read y r=Peres.initial p := by
    rw [←Peres.packet h]
    unfold r Register.read
    rw [f _ (by unfold lower;omega),f _ (by unfold lower;omega),
      f _ (by unfold lower;omega),f _ (by unfold lower;omega)]
  have z : Register.read (run y 9) (r+9)=raw (gate p) := by
    exact (Register.transfer g (by unfold r index;omega) 9).trans
      (by rw [a];exact (Peres.register _).2.2.2.2.2)
  have u : Peres.Ready (run y 9) (r+9) 9 (gate p) :=
    ⟨Register.kept g 9,by unfold r index;omega,z⟩
  have e := (Peres.second_gate u).cells
  rw [←run_add,show r+9+47=r+56 by omega] at e
  exact ⟨f,z,e⟩

/-- A changed digit cannot disappear from the same moving ray
at any intermediate tick, including after the fixed site reads it. -/
theorem distinct {w v : Digits} {j : Nat} (h : Head.differs w v j)
    (m : Nat) (p : Data) (t : Nat) :
    Rightmost (frame (Stream.install m p w) t) (frame (Stream.install m p v) t)
      (-↑(Stream.beginTime m+j)) :=
  Ruler.front (Beat.difference (Stream.tail m p h)) t

end Rule30.Grid.Wire.Store
