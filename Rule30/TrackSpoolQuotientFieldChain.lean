import Rule30.TrackSpoolQuotientFieldChainCheck
import Rule30.TrackSpoolQuotientFieldChainBridge

/-!
A sequence of literal transfers with no externally supplied bits.
The generated high output at one gate becomes the following gate's
low input. On a high program decision, the low input toggles the
current high operand. On a low decision, the high operand passes.
Both use the same clocks at every address.
-/
namespace Rule30.TrackSpool.Quotient.Field.Chain
open Window
open LampStop.Octave (Op)
open Ruler (frame)

def low (x : Row) (n d : Nat) := frame x (enter slots n d) (site n d)
def data (x : Row) (n d : Nat) := frame x (enter slots n d) (site n d-1)
def out (x : Row) (n d : Nat) := frame x (leave slots n d) (site n d-1)

def Uses (x : Row) (n : Nat) (b : Bool) :=
  ∀d, enter slots n d≤leave slots n d ∧ leave slots n d<enter slots n (d+1) ∧
    out x n d=(data x n d ^^ (b && low x n d)) ∧
    low x n (d+1)=out x n d

variable {x y : Row} {n d : Nat} {b : Bool}

theorem operation (h : Equipped x n b) (d : Nat) :
    out x n d=(data x n d ^^ (b && low x n d)) := by
  have w := first (d:=d) h (writes b) (fun _ _ => rfl)
  rw [←Ruler.add,activeTime,Nat.add_sub_of_le (ordered slots n d).2.1] at w
  exact w

/-- At a gate's output clock, set both this outgoing value and the
next operand arbitrarily. The first transfers intact. The second is
translated by a fixed bit before the next controlled write. -/
theorem two (h : Equipped x n b)
    (e : ∀r>site n d-1,y r=frame x (leave slots n d) r) :
    let j := site n d-1
    let z := frame y (transfer slots n d)
    let u := y (j-1) ^^ bias link b (index d)
    z j=y j ∧ z (j-1)=u ∧
    frame z (activeTime slots n (d+1)) (j-1)=(u ^^ (b && y j)) := by
  have p := moved h (windows ⟨_,inside d⟩) (copies b) e
  have l := congrArg Prod.fst p
  have r := congrArg Prod.snd p
  simp only [pair,offset] at l r
  have a (k : Int) (u : k>site n (d+1)) :
      frame y (transfer slots n d) k=frame x (enter slots n (d+1)) k := by
    rw [nextRay] at u
    have f := Ruler.same (a:=site n d) (fun j t => e j (by omega))
      (transfer slots n d) k (by omega)
    rw [f,←Ruler.add,transfer,Nat.add_sub_of_le (Nat.le_of_lt (ordered slots n d).2.2)]
  have f := first h (writes b) a
  rw [nextRay,l,r] at f
  exact ⟨l,r,f⟩

theorem forward (h : Equipped x n b) (d : Nat) :
    low x n (d+1)=out x n d ∧
    data x n (d+1)=(frame x (leave slots n d) (site n d-1-1) ^^ bias link b (index d)) := by
  obtain ⟨p,a,_⟩ := two (d:=d) h (fun _ _ => rfl)
  rw [←Ruler.add,transfer,Nat.add_sub_of_le (Nat.le_of_lt (ordered slots n d).2.2)] at p a
  rw [low,data,nextRay]
  exact ⟨p,a⟩

theorem run_chain (h : Equipped x n b) : Uses x n b :=
  fun d => ⟨(ordered slots n d).2.1,(ordered slots n d).2.2,operation h d,(forward h d).1⟩

theorem endless (q : Fin 8) (v : List Op) : Uses (board q v) v.length (bit q v) :=
  run_chain (source q v)

end Rule30.TrackSpool.Quotient.Field.Chain
