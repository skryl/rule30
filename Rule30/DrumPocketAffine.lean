import Rule30.DrumPocketDelay

namespace Rule30.MovingReel.Pocket
open ThreadPair (Slot size token front backBit turn evolve act after site shield normal)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option Elab.async false

/-! Two positive copies on the Tern dates. All four diagnostic
outcomes follow from the same installed program. -/
open ThreadPair (plain carry pin tap)

theorem affine (a b : Bool) (d : Edits) (u lag n : Nat) (h : 1<2*u+lag)
    (l : 3*(u+1)+lag<n) :
    let v := 3*u+lag
    let w := 3*(u+1)+lag
    let f := schedule u v w
    let z := entry f (tail n) n a b
    let y := carry z (edits f d)
    tap z u=a ∧ tap z (u+1)=b ∧ pin z v=tap z u ∧ pin z w=tap z (u+1) ∧
      y v (-1)=(tap z u ^^ d u) ∧ y w (-1)=(tap z (u+1) ^^ d (u+1)) := by
  let v := 3*u+lag
  let w := 3*(u+1)+lag
  let f := schedule u v w
  have h1 : u+1<v := by unfold v;omega
  have h2 : v<w := by unfold v w;omega
  have h3 : w<n := l
  have r (i : Nat) (m : i<n) :=
    ports f (tail n) n a b m
  have a0 := (r u (by omega)).2.2
  have b0 := (r (u+1) (by omega)).2.2
  have a1 := (r v (by omega)).1
  have b1 := (r w (by omega)).1
  have a2 := (diagnostic a b d h1 h2 (show v<n by omega)).1
  have b2 := (diagnostic a b d h1 h2 h3).1
  unfold f at a0 b0 a1 b1
  have e : v≠u := by omega
  have j : v≠u+1 := by omega
  have g : w≠u := by omega
  have o : w≠u+1 := by omega
  have s : w≠v := by omega
  simp only [delayed a b plain h1 h2,pulse,if_true,if_neg e,if_neg j,if_neg g,if_neg o,
    if_neg s,if_neg (show u+1≠u by omega),plain,Bool.xor_false] at a0 b0 a1 b1 a2 b2
  exact ⟨a0,b0,a1.trans a0.symm,b1.trans b0.symm,
    a2.trans (congrArg (fun x=>x ^^ d u) a0.symm),
    b2.trans (congrArg (fun x=>x ^^ d (u+1)) b0.symm)⟩

end Rule30.MovingReel.Pocket
