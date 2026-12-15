import Rule30.WatchHeadShadowReload

/-! The same conditional operations occur after a finite timing
transfer. The final incoming bit is already at the cut. Its future
cannot affect the deep operations in this short interval. -/
namespace Rule30.HeadShadow
open Packet Plan.Packed Ruler HeadChip HeadFork
open HeadLift (beat drive belt Rail Quiet)
open Quad.Glider.Courier (Below paste)

structure Copied (x : Row) (e : Receiver) (i m : Nat) (v : Pair e i) : Prop where
  lower : ∀ w,e.count x w=(2^i*m)%2^w
  common : ∀ j,e.ray i<j → j<e.j → x j=e.seed j
  raw : x (e.ray i)=(e.seed (e.ray i) ^^ decide (m%2=1))
  use : ∀ b,Uses (frame x (v.choose b).u) (e.ray i)
      (b ^^ decide (m%2=1)) (v.choose b).kind
  retained : ∀ b,∀ t≤(v.choose b).u+3,∀ w,
      e.decodeAt t i 0 (frame x t) w=(2^i*m)%2^w

variable {e : Receiver} {i m : Nat} {x : Row}

theorem copied (v : Pair e i) (h : Below x (e.phase (2^i*m)) e.j) :
    Copied x e i m v := by
  refine ⟨fun _ => e.decode _ _ _ h,?_,?_,v.read _ h,fun b t l w => v.preserve _ h b t w l⟩
  · intro j a b
    have f := e.intact i m 0 j a
    rw [Nat.add_zero,origin,Receiver.spacing,Nat.mul_assoc] at f
    exact (h _ b).trans f
  have f := e.value i m 0
  rw [Nat.add_zero,origin,Receiver.spacing,Nat.mul_assoc] at f
  exact (h _ (by have := (e.bounded i).2;omega)).trans f

theorem every (v : Pair e i) (m : Nat) : Copied (e.phase (2^i*m)) e i m v :=
  copied v (fun _ _ => rfl)

theorem Copied.dual {v : Pair e i} (a : Copied x e i m v) :
    let r := e.ray i
    let b := decide (m%2=1)
    let u := (v.choose b).u
    let t := (v.choose (!b)).u
    u<15 ∧ t<15 ∧ u≠t ∧
    frame x (u+1) (r-1)=frame x u (r-1) ∧
    frame x (t+1) (r-1)=(!frame x t (r-1)) := by
  let b := decide (m%2=1)
  dsimp only
  have f := a.use b
  have g := a.use (!b)
  refine ⟨v.soon _,v.soon _,?_,?_,?_⟩
  · change (v.choose b).u ≠ (v.choose (!b)).u
    cases b
    · exact v.different
    exact Ne.symm v.different
  · rw [add]
    simpa only [b,Bool.xor_self,Bool.xor_false] using f.2.2.1
  rw [add]
  have l : ∀ z : Bool,((!z) ^^ z)=true := by decide
  simpa only [b,l,Bool.xor_true] using g.2.2.1

theorem fork {a : Stage} {as : Script} {us : Program} {j : Int} {q : Bool}
    (h : Running x j q (a::as) us) (ok : a.valid q) (g : HeadFork.valid false as)
    (v : Pair (after a j as us g) i) (u : a.due q=2^i*m) :
    Copied (frame x (a.time+15*a.due q)) (after a j as us g) i m v := by
  have d := shadow h ok g (t:=15*a.due q) (Nat.le_refl _)
  apply copied v
  rw [←u]
  exact d

end Rule30.HeadShadow
