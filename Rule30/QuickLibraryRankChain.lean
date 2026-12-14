import Rule30.QuickLibraryRankLink

/-!
Program two widely separated controllers independently. A single
initial row then executes the same cascade infinitely often. The
two scans coincide with two successive visits of the second controller.
No upper input depends on any payload at the third controller.
-/
namespace Rule30.Quick.Seven.Library.Rank
open Braid Seal Courier

def chain (y : Row) (j r u : Int) (n k : Nat) (p q : Plan) (a b c d : Bool) :=
  request (request y j u (nextLevel n k) q c d) j r n p a b

def Exit (f x : Row) (j r : Int) (n : Nat) (p : Plan) (a b : Bool) (go : Prop) :=
  let c := earlier x j r n p 3
  let d := later x j r n p 3
  (a≠c → First f j (r-1)) ∧ (a=c → b≠d → First f j (r-2)) ∧ (a=c → b=d → go)

variable {x y : Row} {j r u v : Int} {n k h : Nat} {p q o : Plan} {s t w : Keys}

theorem Device.only (g : Device x j r n p s) (e : Upper (r-1) y x)
    (a b : Bool) (m : Int) (f : m≠r-1) (z : m≠r-2) :
    request y j r n p a b m=y m := by
  obtain ⟨_,c,d,_⟩ := g.program e a b
  by_cases l : m<r-2
  · exact d _ l
  exact c m (by omega)

theorem Device.four_inputs (g : Device x j r n p s) (f : Device x j u (nextLevel n k) q t)
    (e : Upper (u-1) y x) (a b c d : Bool) (m : Int)
    (hr : m≠r-1) (hr' : m≠r-2) (hu : m≠u-1) (hu' : m≠u-2) :
    chain y j r u n k p q a b c d m=y m := by
  have lt := g.distance f
  have high := (f.program e c d).1
  have er : Upper (r-1) (request y j u (nextLevel n k) q c d) x :=
    fun _ _ => high _ (by omega)
  rw [chain,g.only er _ _ _ hr hr',f.only e _ _ _ hu hu']

theorem successor (x : Row) (n k m : Nat) :
    launch x (nextLevel n k) m=moving (launch x n (round k m)) (periodAt (nextLevel n k)) := by
  rw [synchronize]
  unfold launch Courier.visit
  rw [←moving_add,show (2*m+2)*periodAt (nextLevel n k)=
    (2*m+1)*periodAt (nextLevel n k)+periodAt (nextLevel n k) from Nat.succ_mul _ _]

theorem Device.cascade (g : Device x j r n p s) (f : Device x j u (nextLevel n k) q t)
    (z : Device x j v (nextLevel (nextLevel n k) h) o w) (e : Upper (v-1) y x)
    (a b c d : Bool) (m : Nat) :
    let j₁ := round h m
    let j₀ := round k j₁
    let N := nextLevel n k
    let l := chain y j r u n k p q a b c d
    let i := launch l n j₀
    let i' := moving i (periodAt N)
    Pair (meeting l j r n p s j₀) r false a b ∧
    Exit i x j r n p a b
      (First i j u ∧
       Pair (meeting l j u N q t j₁) u false c d ∧
       Exit i' x j u N q c d (First i' j v)) := by
  intro j₁ j₀ N l i i'
  have ru := g.distance f
  have uv := f.distance z
  have eu : Upper (u-1) y x := fun _ _ => e _ (by omega)
  let y' := request y j u N q c d
  have y₁ : Upper (u-1) y' x := (f.program eu c d).1
  have yr : Upper (r-1) y' x := fun _ _ => y₁ _ (by omega)
  have out := (g.program yr a b).2.2.2 k j₁
  have drive := g.programmed yr a b k j₁
  refine ⟨out.2.2,drive.1,drive.2.1,fun pa pb => ?_⟩
  have pass : l=y' := by
    change request y' j r n p a b=y'
    rw [pa,pb,g.keep (y:=y') (fun _ _ => y₁ _ (by omega))]
  change First (launch l n (round k j₁)) j u ∧ Pair (meeting l j u N q t j₁) u false c d ∧
    Exit (moving (launch l n (round k j₁)) (periodAt N)) x j u N q c d
      (First (moving (launch l n (round k j₁)) (periodAt N)) j v)
  rw [pass,←successor]
  have gate := f.programmed eu c d h m
  refine ⟨(g.route f y₁ j₁).2.2.2.1,((f.program eu c d).2.2.2 h m).2.2,
    gate.1,gate.2.1,fun pc pd => ?_⟩
  have open_gate : y'=y := by
    unfold y' N
    rw [pc,pd,f.keep (y:=y) (fun _ _ => e _ (by omega))]
  rw [open_gate]
  exact (f.route z e m).2.2.2.1

end Rule30.Quick.Seven.Library.Rank
