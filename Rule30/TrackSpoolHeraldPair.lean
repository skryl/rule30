import Rule30.TrackSpoolHeraldSafe

/-!
Two positive reads, eighteen pops apart, on residues two and four
of the eight-rule clock. No intervening values are tested.
-/
namespace Rule30.TrackSpool.Herald
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track Mode
set_option Elab.async false
set_option maxHeartbeats 680000

def Pair {p : CTS.Program} (x : CTS.Config p) (i : Nat) := Pop x i 2 ∧ Pop x (i+18) 4

namespace Pair
variable {q : CTS.Program} {P : Word} {s : Weave.State}

theorem later {x y : CTS.Config q} {i k : Nat} (e : iterateSource CTS.next x k=y)
    (d : k≤i) (r : Pair x i) : Pair y (i-k) := by
  subst y
  unfold Pair Pop High
  simp only [←Code.plus,show k+(i-k)=i by omega,show k+(i-k+18)=i+18 by omega]
  exact r

theorem prefixLow {i : Nat} {v : Word} (l : i<14)
    (h : 2≤v.length) (e : (Weave.slot false).val+i=4 ∨ (Weave.slot false).val+i=12)
    (f : (Weave.input v)[i]?=some true) : False := by
  match v with
  | [] | [_] => simp at h
  | a::b::v =>
    change 0+i=4 ∨ 0+i=12 at e
    rcases (show i=4 ∨ i=12 by omega) with rfl|rfl <;>
      cases a <;> cases b <;> exact Bool.false_ne_true (Option.some.inj (show some false=some true from f))

theorem noFour (n : P≠[]) (h : Clean P s) {i : Nat} (l : i<14)
    (f : Pop (Weave.start (Track.machine P).compile s) i 4) : False := by
  have a := Triple.wide h.1
  have r := Timing.cut (Weave.start (Track.machine P).compile s) i (by omega)
  have g := (congrArg Fin.val r.1.symm).trans f.2
  change ((Weave.slot s.1).val+i)%8=4 at g
  have k : (Weave.input s.2)[i]?=some true := r.2.symm.trans f.1
  cases p : s.1
  · rw [p] at g
    apply prefixLow l (Triple.large h.1) _ k
    simp [Weave.slot] at g ⊢;omega
  rw [p] at g
  obtain ⟨u,b⟩ := two n h p
  rw [b] at k
  simp [Weave.slot] at g
  rcases (show i=0 ∨ i=8 by omega) with rfl|rfl <;> exact Bool.false_ne_true (Option.some.inj (show some false=some true from k))

theorem middle (n : P≠[]) (h : Clean P s) {x : CTS.Config (Weave.program (Track.machine P).compile)}
    {i : Nat} (a : Triple.Aligned 2 x.tape) (l : i<x.tape.length)
    (e : iterateSource CTS.next x x.tape.length=Weave.start (Track.machine P).compile s)
    (r : Pair x i) : False := by
  have f := a.2 i ((Timing.cut x i l).2.symm.trans r.1.1)
  have m : x.tape.length≤i+18 := by
    apply Nat.le_of_not_gt
    intro d
    have j := a.2 _ ((Timing.cut x (i+18) d).2.symm.trans r.2.1)
    omega
  apply noFour n h (i:=i+18-x.tape.length) (by omega)
  rw [←e]
  unfold Pop High
  rw [←Code.plus,show x.tape.length+(i+18-x.tape.length)=i+18 by omega]
  exact r.2

theorem exclude (p : P[0]?=some true) (h : Clean P s) (j : Nat)
    (r : Pair (Weave.start (Track.machine P).compile s) j) : False := by
  induction j using Nat.strongRecOn generalizing s with
  | ind j ih =>
    let c := (Track.machine P).compile
    let y := Weave.pivot c s.1 (Weave.stream c s)
    have d : 16≤8*s.2.length := by have := Triple.large h.1;omega
    by_cases t : j<8*s.2.length
    · exact Timing.first_low_mod c s j t (by rw [r.1.2]) r.1.1
    have u := nextClean p h
    have v := later (Weave.middleAt c s) (Nat.le_of_not_gt t) r
    have e : iterateSource CTS.next y y.tape.length=
        Weave.start c ((Track.machine P).turn s) := by
      rw [Code.cycle]
      change Code.pass (Weave.pivot _ _ _) = _
      rw [Weave.second]
      exact congrArg (Weave.start c) ((Track.machine P).exactly s)
    by_cases z : j-8*s.2.length<y.tape.length
    · have n : P≠[] := by intro q;rw [q] at p;contradiction
      exact middle n u (Triple.second (Weave.stream c s)) z e v
    exact ih _ (show j-8*s.2.length-y.tape.length<j by omega) u (later e (by omega) v)

end Pair
end Rule30.TrackSpool.Herald
