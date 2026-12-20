import Rule30.GridRevisitPatchBlock
import Rule30.HiddenFollowRefire

/-!
A tiny returning patch. At four-tick intervals, three raw cells
form a modulo-eight down counter. All three are independently
editable and the western continuation is arbitrary. The generic
fresh register theorem then extends it to unbounded precision.
-/
namespace Rule30.Grid.Revisit.Meter.Patch.Four
open Ruler (frame)
open HiddenTile.Relay (play)
open HiddenFollow.Loop.Refire (East)

def pack (h m l : Bool) := 144+h.toNat+2*m.toNat+8*l.toNat
def At (x : Row) (h m l : Bool) := East x (-7) (pack h m l)
def seed : Row := fun i => if i< -7 then false else (pack false false false).testBit (i+7).toNat

variable {x : Row} {h m l : Bool}

theorem read (g : At x h m l) :
    x (-7)=h ∧ x (-6)=m ∧ x (-5)=false ∧ x (-4)=l ∧
    x (-3)=true ∧ x (-2)=false ∧ x (-1)=false ∧ x 0=true ∧ ∀i,0<i → x i=false := by
  have z := (by decide : ∀h m l : Bool,
      (pack h m l).testBit 0=h ∧ (pack h m l).testBit 1=m ∧
      (pack h m l).testBit 2=false ∧ (pack h m l).testBit 3=l ∧
      (pack h m l).testBit 4=true ∧ (pack h m l).testBit 5=false ∧
      (pack h m l).testBit 6=false ∧ (pack h m l).testBit 7=true) h m l
  refine ⟨(g 0).trans z.1,(g 1).trans z.2.1,(g 2).trans z.2.2.1,
    (g 3).trans z.2.2.2.1,(g 4).trans z.2.2.2.2.1,(g 5).trans z.2.2.2.2.2.1,
    (g 6).trans z.2.2.2.2.2.2.1,(g 7).trans z.2.2.2.2.2.2.2,fun i u => ?_⟩
  rw [show i=(-7:Int)+↑(i+7).toNat by omega,g]
  have b := (by decide : ∀h m l : Bool,pack h m l<2^8) h m l
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega)))

theorem step (g : At x h m l) :
    At (frame x 4) (h ^^ (!m && !l)) (m ^^ !l) (!l) := by
  have u := East.track g 4
  rw [(by decide : ∀h m l : Bool,
    play (pack h m l) 4=pack (h ^^ (!m && !l)) (m ^^ !l) (!l)) h m l] at u
  exact u

def count (n : Nat) := (8-n%8)%8

theorem start : At seed false false false := by
  intro i
  rw [seed,if_neg (by omega),show ((-7:Int)+↑i+7).toNat=i by omega]

theorem turn (n : Nat) :
    At (frame seed (4*n)) ((count n).testBit 2) ((count n).testBit 1) ((count n).testBit 0) := by
  induction n with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact start
  | succ n ih =>
    rw [Nat.mul_succ,Ruler.add]
    have u := step ih
    have g : ∀q : Fin 8,
        ((count q).testBit 2 ^^ (!(count q).testBit 1 && !(count q).testBit 0))=
          (count (q.val+1)).testBit 2 ∧
        ((count q).testBit 1 ^^ !(count q).testBit 0)=(count (q.val+1)).testBit 1 ∧
        (!(count q).testBit 0)=(count (q.val+1)).testBit 0 := by decide
    have a := g ⟨n%8,by omega⟩
    dsimp only at a
    rw [show count (n%8)=count n by unfold count;omega,
        show count (n%8+1)=count (n+1) by unfold count;omega] at a
    rwa [a.1,a.2.1,a.2.2] at u

theorem static (g : At x h m l) (i : Int) (u : -3≤i) : x i=seed i := by
  have q := (read g).2.2.2.2
  have b := (read start).2.2.2.2
  rcases show i= -3 ∨ i= -2 ∨ i= -1 ∨ i=0 ∨ 0<i by omega with rfl|rfl|rfl|rfl|p
  · exact q.1.trans b.1.symm
  · exact q.2.1.trans b.2.1.symm
  · exact q.2.2.1.trans b.2.2.1.symm
  · exact q.2.2.2.1.trans b.2.2.2.1.symm
  exact (q.2.2.2.2 _ p).trans (b.2.2.2.2 _ p).symm

theorem pulse : Clock seed (-3) 0 4 := by
  have g := read start
  refine ⟨⟨?_,g.2.2.2.2.2.2.2.2,g.2.2.2.2.2.2.2.1⟩,by decide,static (step start)⟩
  intro i u
  rcases show i< -7 ∨ i= -7 ∨ i= -6 ∨ i= -5 ∨ i= -4 by omega with p|rfl|rfl|rfl|rfl
  · exact if_pos p
  · exact g.1
  · exact g.2.1
  · exact g.2.2.1
  exact g.2.2.2.1

theorem first : pulse.ray 0= -4 ∧ pulse.ray 1= -6 ∧ pulse.ray 2= -7 := by
  have g := read start
  have a := read (turn 1)
  have b := read (turn 2)
  have d := read (turn 4)
  refine ⟨(pulse.digit 0).edge.unique ⟨?_,fun i u => static (turn 1) i (by omega)⟩,
    (pulse.digit 1).edge.unique ⟨?_,?_⟩,(pulse.digit 2).edge.unique ⟨?_,?_⟩⟩
  · rw [g.2.2.2.1,show 4*2^0=4*1 by rfl,a.2.2.2.1];decide
  · rw [g.2.1,show 4*2^1=4*2 by rfl,b.2.1];decide
  · intro i u
    rcases show i= -5 ∨ i= -4 ∨ -3≤i by omega with rfl|rfl|q
    · exact b.2.2.1.trans g.2.2.1.symm
    · exact b.2.2.2.1.trans g.2.2.2.1.symm
    exact static (turn 2) _ q
  · rw [g.1,show 4*2^2=4*4 by rfl,d.1];decide
  intro i u
  rcases show i= -6 ∨ i= -5 ∨ i= -4 ∨ -3≤i by omega with rfl|rfl|rfl|q
  · exact d.2.1.trans g.2.1.symm
  · exact d.2.2.1.trans g.2.2.1.symm
  · exact d.2.2.2.1.trans g.2.2.2.1.symm
  exact static (turn 4) _ q

end Rule30.Grid.Revisit.Meter.Patch.Four
