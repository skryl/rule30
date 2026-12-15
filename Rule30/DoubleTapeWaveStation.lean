import Rule30.DoubleTapeWaveCode

/-! A single physical site receives a self-timed Boolean. Its first
occurrence of the ten-bit tag is immediately followed by the command.
There are no restrictions on later occurrences. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave
open Ruler
set_option Elab.async false

def station (j : Int) (k : Nat) := j-8*k-1

def First (x : Row) (s : Int) (t : Nat) (q : Bool) :=
  tag x s t ∧ (∀ u<t, ¬tag x s u) ∧ run x (t+10) s=q

def accepted (x : Row) := ∃ t, First x 0 t true

theorem readFrame (x : Row) (s : Int) (t : Nat) :
    run x t s=frame x t (s-t) := by rw [frame,Int.sub_add_cancel]

theorem readLater (x : Row) (s : Int) (u t : Nat) :
    run x (u+t) s=run (frame x u) t (s-u) := by
  rw [readFrame,readFrame,Ruler.add,show s-↑(u+t:Nat)=s-u-t by omega]

theorem tag.translate (x : Row) (s : Int) (u t : Nat) :
    tag x s (u+t) ↔ tag (frame x u) (s-u) t := by
  unfold tag
  simp only [Nat.add_assoc,readLater x s u]

theorem readMoved (x : Row) (s : Int) (t : Nat) : run (shift x s) t 0=run x t s := by
  rw [readFrame,readFrame,move,shift,show 0-(t:Int)+s=s-t by omega]

variable {x : Row} {j s : Int} {q : Bool} {t : Nat}

theorem First.moved (h : First x s t q) : First (shift x s) 0 t q := by
  simpa only [First,tag,readMoved] using h

theorem First.accepts (h : First x 0 t q) : accepted x ↔ q=true := by
  constructor
  · rintro ⟨u,g⟩
    have eq : u=t := by
      rcases Nat.lt_trichotomy u t with e|e|e
      · exact False.elim (h.2.1 _ e g.1)
      · exact e
      exact False.elim (g.2.1 _ e h.1)
    subst u
    exact h.2.2.symm.trans g.2.2
  intro e
  exact ⟨t,e ▸ h⟩

theorem firstTag (h : ∀ i<j, x i=Direction.Cascade.profile j i) (k t : Nat)
    (early : t+9≤8*k) : tag x (station j k) t ↔ t+9=8*k := by
  let a := t/8
  let r := t%8
  let d := k-a
  have sum : 8*a+r=t := by unfold a r;omega
  have lo : 2≤d := by unfold d a;omega
  have hi : r<8 := by unfold r;omega
  have same (i : Int) (hi : i<j-16*a) :
      frame x (8*a) i=Direction.Cascade.profile (j-16*a) i := by
    rw [←march j a i (by omega)]
    apply light_cone
    intro u _ _
    exact h _ (by omega)
  rw [←sum,tag.translate,
    show station j k-↑(8*a:Nat)=j-16*a-8*d-1 by unfold station d;omega,
    sync _ _ _ lo hi (fun i _ _ => same i (by omega))]
  unfold d
  omega

theorem Tail.sample (h : Tail x j) (k : Nat) :
    run x (8*k+1) (station j k)=x j := by
  obtain ⟨live,flag⟩ := h.shift k
  have z := live.head.1 14 (by decide)
  have y := live.head.1 15 (by decide)
  rw [show j-16*k-16+↑(14:Nat)=j-16*k-2 by omega] at z
  rw [show j-16*k-16+↑(15:Nat)=j-16*k-1 by omega] at y
  have z0 : frame x (8*k) (j-16*k-2)=false := z.trans (by decide)
  have y0 : frame x (8*k) (j-16*k-1)=false := y.trans (by decide)
  rw [readFrame,Ruler.add,tick,show station j k-↑(8*k+1:Nat)=j-16*k-2 by unfold station;omega,
    show j-16*k-2+1=j-16*k-1 by omega,Int.sub_add_cancel,z0,y0,flag]
  simp

theorem Tail.arrival (h : Tail x j) (e : ∀ i<j, x i=Direction.Cascade.profile j i)
    (k : Nat) (lo : 2≤k) : First x (station j k) (8*k-9) (x j) := by
  refine ⟨(firstTag e k _ (by omega)).mpr (by omega),?_,?_⟩
  · intro u hu tagAt
    have := (firstTag e k _ (by omega)).mp tagAt
    omega
  rw [show 8*k-9+10=8*k+1 by omega,h.sample]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave
