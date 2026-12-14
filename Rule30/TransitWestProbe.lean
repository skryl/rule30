import Rule30.TransitWestDeep
import Rule30.TransitWestMachine

/-!
One source-sensitive read followed by an arbitrary user program.
Normalize the first differing visible symbol by loading the reference
bit and executing XOR. All remaining gates see a literal zero for the
reference and a literal one for the other member of the pair.
-/
namespace Rule30.Transit.West
open Gates (Instruction result done width machine)
open Carrier (ray background)
open Ruler (frame)

def classify (x y : Row) (d : Int) (T : Nat) (w : List Instruction) :=
  let n := index x y d T
  (read x d n (side x y d n), (6 : Fin 16)) :: w

def entry (x y : Row) (d : Int) (T : Nat) :=
  let n := index x y d T
  address 15 n (side x y d n)

def probe (x y : Row) (d : Int) (T : Nat) (w : List Instruction) :=
  let n := index x y d T
  machine x d n (side x y d n) (classify x y d T w)

def finish (x y : Row) (d : Int) (T : Nat) (w : List Instruction) :=
  done (index x y d T) (classify x y d T w)

variable {x y : Row} {d : Int} {T n i j : Nat}

theorem Test.setup (_p : Test x y d T) (w : List Instruction) (u v : Row) :
    let a := entry x y d T
    let f := probe x y d T w
    let W := width (index x y d T) (classify x y d T w)
    (∀ j : Int, j≤-↑W → f u j=background j) ∧
      (∀ j<a, f u j=f v j) ∧ ∀ t, Supplies (frame (f u) t) a (frame u t) d :=
  Gates.layout _ _ _ _ _ _ _

theorem Test.program (p : Test x y d T) (w : List Instruction) :
    let f := probe x y d T w
    let s := finish x y d T w
    Gates.Held (f x) s (result w false) ∧ Gates.Held (f y) s (result w true) := by
  obtain ⟨hx,hy,ne⟩ := p.first.site
  have ref := Gates.output (x:=x) (fun _ _ => rfl) hx (classify x y d T w)
  have other := Gates.output p.first.prior hy (classify x y d T w)
  have same (a : Bool) : Register.eval 6 a a=false := by decide +revert
  have diff (a b : Bool) (e : a≠b) : Register.eval 6 a b=true := by decide +revert
  simp only [classify,result,List.foldl_cons,same,diff _ _ ne] at ref other
  exact ⟨ref,other⟩

theorem Test.prior (p : Test x y d T) (w : List Instruction) :
    let f := probe x y d T w
    let a := entry x y d T
    ∀ t, t≤index x y d T → ∀ j<a, frame (f x) t j=frame (f y) t j := by
  intro f a t le j lt
  have e := unchanged (x:=x) (y:=y) (d:=d) (n:=t)
    (fun k l => p.first.prior k (by omega)) a
    (build x d a (index x y d T) (Gates.station (index x y d T) (classify x y d T w)))
    (j+2*t) (by omega)
  rw [ray,ray,show j+2*t-↑t=j+↑t by omega] at e
  exact e

/-- Every pair of distinct phases, including the arbitrarily deep
pairs in unbounded, can control any sequence of two-input gates. -/
theorem process (h : Sense.Level x d n) (lo : i<2^(n+1)) (hi : j<2^(n+1)) (ne : i≠j)
    (w : List Instruction) (k : Nat) :
    let u := frame x i
    let v := frame x j
    let T := 2^(n+1)
    let f := probe u v d T w
    let t := finish u v d T w+4*k
    ray (f u) t 15=result w false ∧ ray (f v) t 15=result w true ∧
      Supplies (frame (f u) t) (entry u v d T) (frame u t) d ∧
      Supplies (frame (f v) t) (entry u v d T) (frame v t) d := by
  have p := (phases h lo hi ne).1
  obtain ⟨u,v⟩ := p.program w
  exact ⟨u.hold k,v.hold k,(p.setup w _ x).2.2 _,(p.setup w _ x).2.2 _⟩

end Rule30.Transit.West
