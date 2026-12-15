import Rule30.CompassBellApertureSevenTwistWires

/-!
Each command contributes three generated one-head instructions on
the same ordinary cyclic run. The first two encode both alternatives.
The third is the previously computed state. The next frame of interest
contains the selected value in its own state position.
-/
namespace Rule30.Watched.Control.Seven.Edge.Anchor
open Scan ScanHead
open Twist (Command Trace cost remaining endSite offset)

inductive Driven (a : Configuration) : Nat → List Command → Bool → Prop
  | stop {n i b} (u : n≤i) (x : Action a 0 i b) : Driven a n [] b
  | cons {n i j k b cs} {g : Command} (u : n≤i) (w : i<j) (z : j<k)
      (x : Action a 0 i g.1) (y : Action a 0 j g.2) (v : Action a 0 k b)
      (t : Driven a (k+1) cs (Twist.next g b)) : Driven a n (g::cs) b

theorem Driven.earlier {a : Configuration} {n m : Nat} {cs : List Command} {b : Bool}
    (h : Driven a m cs b) (u : n≤m) : Driven a n cs b := by
  cases h with
  | stop p e => exact .stop (Nat.le_trans u p) e
  | cons p e f g x y z => exact .cons (Nat.le_trans u p) e f g x y z

variable {s : Row} {L R d D r : Nat} {t : Nat → Nat}

theorem index_lt {i j : Nat} {a b : Bool} (u : i<j) (w : d%7=0) :
    index L R t d i a<index L R t d j b := by
  have h : Edge.phase d=Edge.phase 0 := Fin.ext w
  have v (x : Bool) : reader.addr (symbol d (binary x false))<3384 := by
    unfold symbol
    rw [h]
    cases x <;> decide +kernel
  have z := v a
  unfold index relative
  omega

theorem Timeline.pulse (h : Timeline s L R D t)
    (q : ∀ i<t D,¬table.Mark (iterateSource CTS.next (begin s L R) i))
    (u : 16≤d) (v : d<D) (p : d%7=0) (j : Nat) (b : Bool)
    (l : 0<j) (w : d+L+1+j<width L R d) (a : run s d (1+↑j)=b) :
    let k := index L R t d j b
    t d≤k ∧ k<t (d+1) ∧ Action (begin s L R) 0 k b := by
  have z := h.read u v j l w
  dsimp only at z
  rw [a] at z
  have y : Edge.phase d=Edge.phase 0 := Fin.ext p
  refine ⟨z.1,z.2.1,?_,?_⟩
  · simpa only [Fires,address,symbol,y] using z.2.2.2
  intro i g
  exact q _ (Nat.lt_of_le_of_lt g (Nat.lt_of_lt_of_le z.2.1 (h.mono v (Nat.le_refl _))))

theorem Timeline.driven (h : Timeline s L R D t)
    (q : ∀ i<t D,¬table.Mark (iterateSource CTS.next (begin s L R) i))
    (cs : List Command) (b : Bool) (u : 16≤d) (p : d%7=0) (l : d+cost cs<D)
    (w : remaining r cs≤R) (v : Trace r cs b (run s d)) :
    Driven (begin s L R) (t d) cs b := by
  induction cs generalizing d b with
  | nil =>
    have y : r≤R := w
    obtain ⟨a,_,f⟩ := h.pulse q u (by omega) p (15*r+2) b (by omega)
      (by unfold width;omega) (by
        rw [show (1+↑(15*r+2:Nat):Int)=endSite r+3 by unfold endSite;omega]
        exact v)
    exact .stop a f
  | cons g cs ih =>
    obtain ⟨e,f,z,k⟩ := v
    let j := remaining r cs
    rw [Twist.span] at l
    rw [Twist.space] at w
    have c : j+5≤R := w
    obtain ⟨a,_,x⟩ := h.pulse q u (by omega) p (15*j+66) g.1 (by omega)
      (by unfold width;omega) (by
        rw [show (1+↑(15*j+66:Nat):Int)=Twist.offset j+21 by unfold Twist.offset endSite;omega]
        exact e)
    obtain ⟨_,_,y⟩ := h.pulse q u (by omega) p (15*j+72) g.2 (by omega)
      (by unfold width;omega) (by
        rw [show (1+↑(15*j+72:Nat):Int)=Twist.offset j+27 by unfold Twist.offset endSite;omega]
        exact f)
    obtain ⟨_,a1,h1⟩ := h.pulse q u (by omega) p (15*j+77) b (by omega)
      (by unfold width;omega) (by
        rw [show (1+↑(15*j+77:Nat):Int)=endSite (j+5)+3 by unfold endSite;omega]
        exact z)
    rw [←run_add] at k
    have a2 := ih _ (d:=d+280) (by omega) (by omega) (by omega) (by omega) k
    have a3 := h.mono (show d+1≤d+280 by omega) (by omega)
    exact .cons a (index_lt (by omega) p) (index_lt (by omega) p) x y h1
      (a2.earlier (by omega))

theorem traced {cs : List Command} (h : Support s L R)
    (v : Trace r cs false (run s 56)) (u : remaining r cs≤R)
    (q : ∀ i<Twist.startTime cs,¬alarm.fires (run s i)) :
    Driven (begin s L R) (begin s L R).tape.length cs false := by
  obtain ⟨t,x,w,_,f⟩ := timeline h _ q
  have l : 56+cost cs<Twist.startTime cs := by
    unfold Twist.startTime Twist.complete Twist.duration;omega
  have a := w.read (d:=55) (by decide) (by omega) 1 (by decide) (by unfold width;omega)
  have b : (input s L R).length≤t 56 := Nat.le_trans a.2.2.1 (Nat.le_of_lt a.2.1)
  exact (w.driven (fun _ p => f.avoid p) cs false (d:=56) (by decide) (by decide)
    l u v).earlier b

end Rule30.Watched.Control.Seven.Edge.Anchor
