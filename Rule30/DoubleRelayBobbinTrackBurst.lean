import Rule30.DoubleRelayBobbinTrackFiring
import Rule30.DoubleRelayBobbinTrackTripleSound

/-! A phase-four burst is a string of consecutive invocations of the
same literal cyclic-tag command, one per revolution of the table.
A burst on an infinite trajectory lies entirely inside one generation.
It reads a contiguous low interval in one substitution turn. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open Weave (State Machine)
set_option Elab.async false

def Burst {p : CTS.Program} (x : CTS.Config p) (j n : Nat) :=
  ∀i,n > i → Fires x 4 (j+8*i)

namespace Burst
variable {p : CTS.Program} {x y : CTS.Config p} {j k n : Nat}

theorem shift (b : Burst y j n) (h : iterateSource CTS.next x k=y) :
    Burst x (k+j) n := by
  intro i hi
  rw [Nat.add_assoc]
  exact (b i hi).shift h

theorem cut (b : Burst x j n) (h : iterateSource CTS.next x k=y) (l : k≤j) :
    Burst y (j-k) n := by
  subst y
  intro i hi
  rw [Fires,←Code.plus,show k+(j-k+8*i)=j+8*i by omega]
  exact b i hi

theorem window (b : Burst x j n) {i m : Nat} (h : i+m≤n) :
    Burst x (j+8*i) m := by
  intro r hr
  rw [Nat.add_assoc,←Nat.mul_add]
  exact b (i+r) (by omega)

variable {P w : Word}

theorem send (P : Word) (n : Nat) :
    Burst (Weave.start (machine P).compile (true,Z n)) 0 n := by
  intro i hi
  have e : (Z n)[i]?=some false := by rw [Z,List.getElem?_replicate,if_pos hi]
  rw [Nat.zero_add]
  exact Shape.first_fires P true e

private theorem recover {i : Nat} (d : (Weave.input w)[i]?=some true) :
    ∃b : Bool, i%8=b.toNat ∧ w[i/8]?=some b := by
  induction w generalizing i with
  | nil => simp [Weave.input] at d
  | cons a w ih =>
    rw [Weave.input,List.flatMap_cons,←Weave.input] at d
    have l : (Weave.letter a).length=8 := by cases a <;> rfl
    by_cases t : i<(Weave.letter a).length
    · rw [List.getElem?_append_left t] at d
      have z : ∀a (u : Fin (Weave.letter a).length),
          (Weave.letter a)[u.val]?=some true → u.val=a.toNat := by decide
      exact ⟨a,(Nat.mod_eq_of_lt (by omega)).trans (z a ⟨i,t⟩ d),
        by rw [Nat.div_eq_of_lt (show i<8 by omega)];rfl⟩
    rw [List.getElem?_append_right (Nat.le_of_not_gt t),l] at d
    obtain ⟨b,h,v⟩ := ih d
    exact ⟨b,by omega,by rw [show i/8=(i-8)/8+1 by omega];exact v⟩

private theorem primary (q : Bool) (w : Word) (i : Nat) (h : i<8*w.length)
    (b : Fires (Weave.start (machine P).compile (q,w)) 4 i) :
    q=true ∧ i%8=0 ∧ w[i/8]?=some false := by
  have e := Timing.cut (Weave.start (machine P).compile (q,w)) i
    (by change i<(Weave.input w).length;rwa [Weave.length])
  rcases b with ⟨b,d⟩
  rw [e.1] at b
  rw [e.2] at d
  change ((Weave.slot q).val+i)%8=4 at b
  change (Weave.input w)[i]?=some true at d
  obtain ⟨y,f,r⟩ := recover d
  cases q <;> cases y <;> simp [Weave.slot] at b f <;> first | omega | exact ⟨rfl,f,r⟩

private theorem secondary (q : Bool) (w : Word) (i : Nat)
    (l : i<(Weave.middle (Weave.stream (machine P).compile (q,w))).length) :
    ¬Fires (Weave.pivot (machine P).compile q
      (Weave.stream (machine P).compile (q,w))) 4 i := by
  rintro ⟨r,b⟩
  have e := Timing.cut (Weave.pivot (machine P).compile q
    (Weave.stream (machine P).compile (q,w))) i l
  rw [e.1] at r
  rw [e.2] at b
  change ((Weave.slot q).val+i)%8=4 at r
  have g := (Triple.second (Weave.stream (machine P).compile (q,w))).2 _ b
  cases q <;> simp [Weave.slot] at r <;> omega

theorem isolate {s : State} (hP : 0<P.length) (hn : 0<n)
    (g : ¬ Weave.Stops (machine P).compile s)
    (b : Burst (Weave.start (machine P).compile s) j n) :
    ∃k w i, (machine P).state s k=(true,w) ∧
      ∀r,r<n → w[i+r]?=some false := by
  induction j using Nat.strongRecOn generalizing s with
  | ind j ih =>
    rcases s with ⟨q,w⟩
    let c := (machine P).compile
    let y := Weave.pivot c q (Weave.stream c (q,w))
    have a : 16≤y.tape.length := Triple.middle_wide hP g
    have m : iterateSource CTS.next (Weave.start c (q,w)) (8*w.length)=y :=
      Weave.middleAt _ _
    have k : Fires (Weave.start c (q,w)) 4 j := by simpa using b 0 hn
    by_cases d : j<8*w.length
    · obtain ⟨rfl,u,_⟩ := primary _ _ _ d k
      have v : j/8+n≤w.length := by
        apply Classical.byContradiction
        intro t
        have f := b (w.length-j/8) (by omega)
        rw [show j+8*(w.length-j/8)=8*w.length by omega,Fires,m] at f
        exact secondary true w 0 (show 0<y.tape.length by omega) f
      refine ⟨0,w,j/8,rfl,?_⟩
      intro r hr
      rw [show j/8+r=(j+8*r)/8 by omega]
      exact (primary _ _ _ (by omega) (b r hr)).2.2
    have z := b.cut m (by omega)
    by_cases e : j-8*w.length<y.tape.length
    · have t := z 0 hn
      rw [Nat.mul_zero,Nat.add_zero] at t
      exact False.elim (secondary _ _ _ e t)
    let s' := (machine P).turn (q,w)
    have r : iterateSource CTS.next y y.tape.length=Weave.start c s' := by
      rw [Code.cycle]
      change Code.pass (Weave.pivot _ _ _) = _
      rw [Weave.second]
      exact congrArg (Weave.start c) ((machine P).exactly (q,w))
    obtain ⟨k,t,i,v,h⟩ := ih _ (show j-8*w.length-y.tape.length<j by omega)
      (Triple.future g) (z.cut r (by omega))
    exact ⟨1+k,t,i,by rw [Machine.advance];exact v,h⟩

end Burst
end Rule30.DoubleRelay.Bobbin.Track
