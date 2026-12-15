import Rule30.CompassBellApertureSevenTorchWires

/-!
The same unmodified cyclic tag run executes the generated command
and its generated veto before the following command. The first
command in this trace is beyond the entire initial tape.
-/
namespace Rule30.Watched.Control.Seven.Edge.Anchor
open Scan ScanHead

def Action (a : Configuration) (d j : Nat) (b : Bool) :=
  Fires d (binary b false) (iterateSource CTS.next a j) ∧
  (∀ i≤j,¬table.Mark (iterateSource CTS.next a i))

inductive Dialog (a : Configuration) : Nat → List Bool → Prop
  | nil (n : Nat) : Dialog a n []
  | cons {n i j b cs} (u : n≤i) (w : i<j)
      (p : Action a 0 i (!b)) (q : Action a 6 j (!b)) (t : Dialog a (j+1) cs) :
      Dialog a n (b::cs)

theorem Dialog.earlier {a : Configuration} {n m : Nat} {cs : List Bool}
    (h : Dialog a m cs) (u : n≤m) : Dialog a n cs := by
  cases h with
  | nil => exact .nil n
  | cons p e f g z => exact .cons (Nat.le_trans u p) e f g z

variable {s : Row} {L R d D r : Nat} {t : Nat → Nat}

theorem Timeline.action (h : Timeline s L R D t)
    (q : ∀ i<t D,¬table.Mark (iterateSource CTS.next (begin s L R) i))
    (u : 16≤d) (v : d<D) (j e : Nat) (b : Bool) (p : d%7=e%7)
    (l : 0<j) (w : d+L+1+j<width L R d) (a : run s d (1+↑j)=b) :
    ∃ k, t d≤k ∧ k<t (d+1) ∧ (input s L R).length≤k ∧ Action (begin s L R) e k b := by
  have z := h.read u v j l w
  dsimp only at z
  rw [a] at z
  have y : Edge.phase d=Edge.phase e := Fin.ext p
  refine ⟨_,z.1,z.2.1,z.2.2.1,?_,?_⟩
  · simpa only [Fires,address,symbol,y] using z.2.2.2
  intro i g
  exact q _ (Nat.lt_of_le_of_lt g (Nat.lt_of_lt_of_le z.2.1 (h.mono v (Nat.le_refl _))))

theorem Timeline.dialog (h : Timeline s L R D t)
    (q : ∀ i<t D,¬table.Mark (iterateSource CTS.next (begin s L R) i))
    (cs : List Bool) (u : 16≤d) (p : d%7=0) (l : d+Rotor.cost cs≤D)
    (w : Torch.remaining r cs≤R) (v : Torch.Records r cs (run s d)) :
    Dialog (begin s L R) (t d) cs := by
  induction cs generalizing d with
  | nil => exact .nil _
  | cons b cs ih =>
    obtain ⟨f,g,z⟩ := v
    let j := Torch.remaining r cs
    have cap : j+2≤R := by unfold j Torch.remaining;unfold Torch.remaining at w;simp at w;omega
    have a := Torch.positive b
    rw [Rotor.cost] at l
    obtain ⟨i,o,y,_,m⟩ := h.action q u (by omega) (15*j+17) 0 (!b) p (by omega)
      (by unfold width;omega) (by
        rw [show (1+↑(15*j+17:Nat):Int)=Rotor.site j by unfold Rotor.site;omega]
        exact f)
    obtain ⟨k,a0,b0,_,n⟩ := h.action q (d:=d+55) (by omega) (by omega)
      (15*j+1) 6 (!b) (by omega) (by omega) (by unfold width;omega) (by
        rw [run_add,show (1+↑(15*j+1:Nat):Int)=Rotor.contact j+1 by unfold Rotor.contact;omega]
        exact g.2)
    rw [←run_add] at z
    have a1 : (d+Rotor.length b)%7=0 := by have := Torch.period b;omega
    have a2 := ih (d:=d+Rotor.length b) (by omega) a1 (by omega)
      (show j≤R by omega) z
    have u1 := h.mono (show d+1≤d+55 by omega) (by omega)
    have u2 := h.mono (show d+55+1≤d+Rotor.length b by omega) (by omega)
    exact .cons o (by omega) m n (a2.earlier (by omega))

theorem follow {cs : List Bool} (h : Support s L R)
    (v : Torch.Records r (false::cs) s)
    (q : ∀ j<Rotor.cost (false::cs),¬alarm.fires (run s j))
    (u : Torch.remaining r cs≤R) :
    Dialog (begin s L R) (begin s L R).tape.length cs := by
  obtain ⟨t,x,w,_,f⟩ := timeline h _ q
  have a := w.read (d:=139) (by decide)
    (by rw [Rotor.cost,show Rotor.length false=140 by rfl];omega) 1 (by decide)
    (by unfold width;omega)
  have b : (input s L R).length≤t 140 := Nat.le_trans a.2.2.1 (Nat.le_of_lt a.2.1)
  have e := w.dialog (fun _ l => f.avoid l) cs (d:=140) (by decide) (by decide)
    (Nat.le_refl _) u v.2.2
  exact e.earlier b

end Rule30.Watched.Control.Seven.Edge.Anchor
