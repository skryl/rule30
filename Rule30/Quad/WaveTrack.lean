import Rule30.Quad.WaveGate
import Rule30.Cascade

/-! The return at a tap restores the entire strict upper half
and complements the command. The lower half is unrestricted.
A width-w prefix of the lower half returns within 2^w periods. -/
namespace Rule30.Quad.Wave
open Ruler

def Fixed (x : Row) (j : Int) (P : Nat) := ∀ k>j, frame x P k=x k

def Edge (x : Row) (j : Int) (P : Nat) := Rightmost (frame x P) x j

structure Track (x : Row) (j : Int) (u : Mode) (P : Nat) : Prop where
  gate : Open x j u
  edge : Edge x j P
  long : u.finish≤P

variable {x y : Row} {j : Int} {u : Mode} {P t : Nat}

theorem Fixed.shift (h : Fixed x j P) (t : Nat) : Fixed (frame x t) j P := by
  intro k hk
  rw [←add,Nat.add_comm t,add]
  exact same (a:=j+1) (fun i a => h i (by omega)) t _ (by omega)

theorem Fixed.keep (h : Fixed x j P) (e : ∀ i>j,y i=x i) : Fixed y j P :=
  fun k hk => (same (a:=j+1) (fun i a => e i (by omega)) P _ (by omega)).trans
    ((h _ hk).trans (e _ hk).symm)

theorem Fixed.repeat (h : Fixed x j P) (m : Nat) : Fixed x j (P*m) := by
  induction m with
  | zero => intro i hi;rw [Nat.mul_zero,origin]
  | succ m ih =>
    intro i hi
    rw [Nat.mul_succ,add,(h.shift (P*m)) i hi]
    exact ih i hi

theorem Fixed.lower (h : Fixed x j P) (w : Nat) : Fixed x (j-↑w) (P*2^w) := by
  have g : ∀ k<0, Cascade.frame x j (0+P) k=Cascade.frame x j 0 k := by
    intro k hk
    simpa [Cascade.frame,frame,run,show j+↑P-k=j-k+↑P by omega] using
      h (j-k) (by omega)
  intro k hk
  have a := Cascade.repeat_from_tail x j 0 P g w 0 (j-k) (by omega)
  simpa only [frame,Cascade.frame,Nat.zero_add,Int.natCast_zero,Int.add_zero,run,
    show j+↑(P*2^w:Nat)-(j-k)=k+↑(P*2^w:Nat) by omega,show j-(j-k)=k by omega] using a

theorem Fixed.recover (h : Fixed x j P) (w m : Nat) (a : m≤2^w) (k : Int) (e : j-↑w<k) :
    frame (frame x (P*m)) (P*(2^w-m)) k=x k := by
  rw [←add,←Nat.mul_add,Nat.add_sub_of_le a]
  exact h.lower w k e

theorem Fixed.four (h : Fixed x j P) (m : Nat) :
    cells (frame x (P*16*m)) j=cells x j := by
  have g : Fixed x (j-4) (P*16*m) := (h.lower 4).repeat m
  rw [cells,cells,g _ (by omega),g _ (by omega),g _ (by omega),g _ (by omega)]

theorem Edge.fixed (h : Edge x j P) : Fixed x j P := h.2

theorem Edge.change (h : Edge x j P) : frame x P j=(!x j) :=
  (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ h.1

theorem Edge.shift (h : Edge x j P) (t : Nat) : Edge (frame x t) j P := by
  rw [Edge,←add,Nat.add_comm t,add]
  exact front h t

theorem Edge.keep (h : Edge x j P) (e : ∀ i>j,y i=x i) : Edge y j P := by
  refine ⟨?_,h.fixed.keep e⟩
  by_cases b : y j=x j
  · have f : ∀ i≥j,y i=x i := by
      intro i hi
      by_cases z : i=j
      · rwa [z]
      exact e _ (by omega)
    rw [same f P _ (by omega),b]
    exact h.1
  exact (show ∀ a b c d : Bool, a≠b → b≠c → d≠c → a≠d by decide)
    _ _ _ _ (front ⟨b,e⟩ P).1 h.1 b

theorem Edge.parity (h : Edge x j P) (m : Nat) :
    frame x (P*m) j=(x j ^^ decide (m%2=1)) := by
  induction m with
  | zero => simp [origin]
  | succ m ih =>
    rw [Nat.mul_succ,add,(h.shift _).change,ih]
    by_cases e : m%2=1
    · simp [e,show (m+1)%2=0 by omega]
    simp [e,show (m+1)%2=1 by omega]

theorem Track.keep (h : Track x j u P) (e : ∀ i>j,y i=x i) : Track y j u P :=
  ⟨h.gate.keep e,h.edge.keep e,h.long⟩

theorem Track.always (h : Track x j u P) (m : Nat) : Track (frame x (P*m)) j u P :=
  h.keep (h.edge.fixed.repeat m)

theorem Track.transfer (h : Track x j u P) (e : ∀ i>j,y i=frame x u.finish i) :
    Track (frame y (P-u.finish)) j u P ∧ frame y (P-u.finish) j=y j := by
  let t := P-u.finish
  let z := frame x u.finish
  have a : frame z t=frame x P := by
    unfold z t
    rw [←add,Nat.add_sub_of_le h.long]
  have b : frame z t j=z j := by
    rw [a,h.edge.change]
    exact (congrArg Bits.c h.gate.finish).symm
  have g : ∀ i>j,frame y t i=x i := by
    intro i hi
    rw [same (x:=y) (y:=z) (a:=j+1) (fun k hk => e k (by omega)) t _ (by omega),
      a,h.edge.fixed _ hi]
  refine ⟨h.keep g,?_⟩
  by_cases d : y j=z j
  · have f : ∀ i≥j,y i=z i := by
      intro i hi
      by_cases v : i=j
      · rwa [v]
      exact e i (by omega)
    exact (same f t _ (by omega)).trans (b.trans d.symm)
  have w := (front (show Rightmost y z j from ⟨d,e⟩) t).1
  rw [b] at w
  exact (show ∀ a b c : Bool, a≠b → c≠b → a=c by decide) _ _ _ w d

theorem Track.returned (h : Track x j u P) :
    Track (frame x P) j u P ∧ frame x P j=frame x u.finish j := by
  have g := h.transfer (y:=frame x u.finish) (fun _ _ => rfl)
  rwa [←add,Nat.add_sub_of_le h.long] at g

end Rule30.Quad.Wave
