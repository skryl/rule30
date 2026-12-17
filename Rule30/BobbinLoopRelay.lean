import Rule30.BobbinLoopCause

/-!
The two ordinary inputs differ at 2563. In one unassisted tick
they produce different last Y bits at 2562. Two other sites also
change. A separate mediation test will hold both side effects fixed.
-/
namespace Rule30.ForwardLoom.Bobbin.Loop
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy.Bud (Stored check)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Fir (view)
open Recurrent (frame frame_add)
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 1400000

def relay (x : Row) (a : Bool) := Hub.replace (early x) 2563 a
def fresh (x : Row) (a : Bool) := run (relay x a) 1
def bridge (x : Row) (a b : Bool) := choose (fresh x a) b
def initial (a : Bool) := relay (home 0) a
def control (a b : Bool) := bridge (home 0) a b

variable {x y : Row}

theorem relayChange (x : Row) (j : Int) : relay x false j≠relay x true j ↔ j=2563 := by
  simp only [relay,Hub.replace]
  split <;> simp_all

theorem plain (g : Round x 3 false y) : relay x false=early x := by
  have a := (returns g).1
  simp only [east,P,List.cons.injEq] at a
  funext j
  rw [relay,Hub.replace]
  split
  · subst j;exact a.2.2.2.2.1.symm
  rfl

theorem normal (g : Round x 3 false y) : fresh x false=moment x := by
  rw [fresh,plain g,early,←run_add]
  rfl

private def pulse := evolve (evolve (Ring.packet 8) 1 ^^^ 2^31) 1

private theorem relayChunk (g : Round x 3 false y) :
    Has (relay x true) 2532 47 (evolve (Ring.packet 8) 1 ^^^ 2^31) := by
  have u : Has (early x) 2532 47 (evolve (Ring.packet 8) 1) := launch g
  have b : ∀ i : Fin 47,(evolve (Ring.packet 8) 1 ^^^ 2^31).testBit i.val=
      (if i.val=31 then true else (evolve (Ring.packet 8) 1).testBit i.val) := by
    decide +kernel
  intro i l
  simp only [relay,Hub.replace,show (2532:Int)+↑i=2563 ↔ i=31 by omega,←u i l]
  exact b ⟨i,l⟩

theorem highChunk (g : Round x 3 false y) :
    Has (fresh x true) 2533 45 (evolve (evolve (Ring.packet 8) 1 ^^^ 2^31) 1) :=
  (relayChunk g).after 1 (by decide)

theorem fanout (g : Round x 3 false y) (j : Int) :
    fresh x false j≠fresh x true j ↔ 2562≤j ∧ j≤2564 := by
  by_cases h : 2562≤j ∧ j≤2564
  · have f : Has (moment x) 2533 45 (evolve (Ring.packet 8) 2) := segment g
    let k := (j-2533).toNat
    have a := f k (by unfold k;omega)
    have b := highChunk g k (by unfold k;omega)
    rw [show (2533:Int)+↑k=j by unfold k;omega] at a b
    rw [normal g,←a,←b]
    exact iff_of_true (by
      rcases (show k=29 ∨ k=30 ∨ k=31 by unfold k;omega) with z|z|z <;>
        rw [z] <;> decide +kernel) h
  have e : fresh x false j=fresh x true j := by
    apply light_cone
    intro i l u
    apply Decidable.byContradiction
    intro q
    have := (relayChange x i).mp q
    omega
  simp [h,e]

theorem loaded (g : Round x 3 false y) (a : Bool) :
    marker (fresh x a)=tag a ∧ active (fresh x a)=P := by
  cases a
  · rw [normal g];exact shown g
  have u (j : Nat) (l : j<45) : fresh x true (2533+↑j)=pulse.testBit j :=
    (highChunk g _ l).symm
  change [fresh x true (2533+↑(25:Nat)),fresh x true (2533+↑(26:Nat)),
      fresh x true (2533+↑(27:Nat)),fresh x true (2533+↑(28:Nat)),fresh x true (2533+↑(29:Nat))]=tag true ∧
    [fresh x true (2533+↑(24:Nat)),fresh x true (2533+↑(36:Nat)),fresh x true (2533+↑(35:Nat)),
      fresh x true (2533+↑(40:Nat)),fresh x true (2533+↑(33:Nat))]=P
  rw [u _ (by decide),u _ (by decide),u _ (by decide),u _ (by decide),u _ (by decide),
    u _ (by decide),u _ (by decide),u _ (by decide),u _ (by decide),u _ (by decide)]
  decide +kernel

theorem patched (g : Round x 3 false y) (a b : Bool) :
    marker (bridge x a b)=tag b ∧ active (bridge x a b)=P := by
  obtain ⟨h,l⟩ := loaded g a
  simp only [marker,tag,List.cons.injEq] at h
  unfold active at l
  simp [bridge,marker,tag,active,choose,Hub.replace,h.1,h.2.1,h.2.2.1,h.2.2.2.1,l]

theorem autonomous (g : Round x 3 false y) (a : Bool) : bridge x a a=fresh x a := by
  have h := (loaded g a).1
  simp only [marker,tag,List.cons.injEq] at h
  funext j
  rw [bridge,choose,Hub.replace]
  split
  · subst j;exact h.2.2.2.2.1.symm
  rfl

end Rule30.ForwardLoom.Bobbin.Loop
