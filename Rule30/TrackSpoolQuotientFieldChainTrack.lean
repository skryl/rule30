import Rule30.TrackSpoolQuotientFieldChainShift

/-!
The short intervals below work at every ray of each physical
block. At one lower address the old low ray becomes an input to
the bridge, so a one-site shift of the verified history suffices.
-/
namespace Rule30.TrackSpool.Quotient.Field.Chain
open Window
open LampStop.Octave (Op)
open Ruler (frame)

def base (n d : Nat) := age n+1776*(d/2388)+8

def History (x : Row) (j : Int) (i : Nat) (u : Path) :=
  ∀t,t<1780 → ∀k : Nat,0<k → i+k<(u.after t).width →
    frame x t (j+↑k)=(u.after t).word.testBit (i+k)

def Equipped (x : Row) (n : Nat) (b : Bool) :=
  Pulse.Blank x 305 ∧ ∀d,
    let z := frame x (base n d)
    History z (site n d) (index d) (lane b) ∧
    History z (site n d-1) (index d) (shifted (lane b))

theorem source (q : Fin 8) (v : List Op) : Equipped (board q v) v.length (bit q v) := by
  refine ⟨fun r h => (outside q v).2 r (by omega),?_⟩
  intro d
  let n := v.length
  let z := frame (board q v) (base n d)
  let u := lane (bit q v)
  have e (t : Nat) (l : t<1780) (k : Nat) (g : index d+k<(u.after t).width) :
      frame z t (site n d+↑k)=(u.after t).word.testBit (index d+k) := by
    have y := local_cell (board q v) n d (fun _ => 8+t) k
    have f := see (train q v (d/2388)) t (index d+k) (by omega) g
    rw [Int.natCast_add,←Int.add_assoc] at f
    rw [stage,←Ruler.add,wait] at y
    rw [show z=frame (board q v) (base n d) by rfl,←Ruler.add,base,
      Nat.add_assoc,Nat.add_assoc]
    exact y.trans f
  refine ⟨fun t l k _ g => e t l k g,?_⟩
  intro t l k a g
  obtain ⟨d',_,w⟩ := shadow u t
  change index d+k<((shifted u).after t).width at g
  change frame z t (site n d-1+↑k)=((shifted u).after t).word.testBit (index d+k)
  rw [show site n d-1+↑k=site n d+↑(k-1:Nat) by omega,e t l _ (by omega),
    show index d+k=index d+(k-1)+1 by omega,w]

variable {x y : Row} {j : Int} {i : Nat} {u : Path} {s : Schedule}

theorem action (l : i<2388) (h : History x j i u)
    (v : (build s 0 u 1780).valid=full)
    (e : ∀r>j,y r=frame x (start s i) r) :
    pair (frame y (stop s i-start s i)) j=(build s 0 u 1780).apply i (pair y j) := by
  have a : Along s 0 1780 i u (fun t => pair (frame y (t-start s i)) j) := by
    intro d z f g
    rw [Nat.zero_add] at f ⊢
    have b : start s i≤d := ((on l z).mp f).1
    have eq (r : Nat) (p : 0<r) (w : r≤2) :
        frame y (d-start s i) (j+↑r)=(u.after d).word.testBit (i+r) := by
      have q := Ruler.same (a:=j+1) (fun k a => e k (by omega)) (d-start s i) (j+↑r) (by omega)
      rw [←Ruler.add,Nat.add_sub_of_le b] at q
      exact q.trans (h d z r p (by omega))
    dsimp only
    rw [show d+1-start s i=d-start s i+1 by omega,Window.step,known]
    have r := eq 1 (by decide) (by decide)
    have w := eq 2 (by decide) (by decide)
    rw [Int.natCast_one] at r
    rw [show ((2:Nat):Int)=2 by rfl] at w
    rw [r,w]
  have g := interval l (by rw [v,Plan.Packed.ones_bit,decide_eq_true l]) a
  rwa [Nat.sub_self,Ruler.origin] at g

end Rule30.TrackSpool.Quotient.Field.Chain
