import Rule30.TrackSpoolClearTable

/-!
Read one field, or any number of consecutive fields in one row.
The physical scan state at their far side is a three-way count.
-/
namespace Rule30.TrackSpool.Clear
open HiddenTile.Ivy.Fifo (Word)
open Cross (border input fill)
set_option Elab.async false
set_option maxHeartbeats 2600000

def instant (d : Nat) := 30*2^d-5
def span (m : Nat) (w : Word) := 20*m*w.length
def Follows (x : Row) (s : Nat) (z : Int) (q : Mode) (m : Nat) (w : Word) (n : Nat) :=
  border x s z 5=q.cells ∧
    ∀ i<span m w+n,Cross.raw x (s+5) (z-↑i)=board z m w (z-↑i)

variable {x : Row} {s m d n : Nat} {z : Int} {q : Mode} {b : Bool} {bs : Word}

theorem later (d : Nat) : instant d+5=30*2^d := by
  have := Nat.two_pow_pos d
  unfold instant
  omega

theorem lead (x : Row) (z : Int) (h : Front.East x z) (d : Nat) :
    border x (instant d) z 5=Mode.fresh.cells := by
  have g (k : Nat) (i : Int) (v : 0<i) :
      Cross.raw x (instant d+k) (z+i)=decide ((2*↑k-i)%5<3) := by
    rw [Cross.raw,Window.downstream h _ _ (by omega),Pulse.travel,Pulse.base]
    apply decide_eq_decide.mpr
    have l := later d
    omega
  simp (disch:=decide) only [border,g]
  decide +kernel

theorem ready (z : Int) (m : Nat) (bs : Word) (h : span m bs+n≤d) :
    Follows (board z m bs) (instant d) z .fresh m bs n := by
  refine ⟨lead _ _ (east _ _ _) _,?_⟩
  intro i l
  rw [Cross.raw,later,show z-↑i+↑(30*2^d:Nat)=z+↑(30*2^d:Nat)-↑i by omega,
    Front.returns (east _ _ _) _ _ (by omega)]

theorem fetch (h : Follows x s z q m (b::bs) n) (u : 0<m) :
    Cross.view x (s+5) z (20*m)=field m b := by
  have t : Cross.view x (s+5) z (field m b).length=field m b := by
    apply Cross.see
    intro i l
    rw [size _ _ u] at l
    have r : i<span m (b::bs)+n := by unfold span;rw [List.length_cons,Nat.mul_succ];omega
    rw [data _ _ _ l,h.2 _ r,head _ _ _ _ _ (by omega),Front.initial,Window.setAt,Pulse.base]
    split <;> split <;> first | rfl | omega | exact congrArg some (decide_eq_decide.mpr (by omega))
  rwa [size _ _ u] at t

theorem pass (h : Follows x s z q m (b::bs) n) (u : 0<m) :
    Follows x s (z-↑(20*m:Nat)) (q.move b) m bs n ∧
    Cross.view x s z (20*m)=spent q b ++ fill (q.move b).band (4*(m-1)) := by
  have v := Cross.block x s z 5 (20*m)
  rw [h.1,fetch h u,transfer] at v
  refine ⟨⟨(congrArg Prod.fst v).symm,?_⟩,(congrArg Prod.snd v).symm⟩
  intro i a
  have t : 20*m+i<span m (b::bs)+n := by
    unfold span at *
    rw [List.length_cons,Nat.mul_succ];omega
  have f := h.2 _ t
  rw [show z-↑(20*m+i:Nat)=z-↑(20*m:Nat)-↑i by omega,
    highSide _ _ _ _ _ (by omega)] at f
  exact f

theorem after (h : Follows x s z (Mode.label d) m bs n) (u : 0<m) :
    Follows x s (z-↑(span m bs)) (Mode.label (d+bs.count false)) m [] n := by
  induction bs generalizing z d with
  | nil => simpa [span] using h
  | cons b bs ih =>
    have a := (pass h u).1
    rw [Mode.step] at a
    have v := ih a
    have p : d+(if b then 0 else 1)+bs.count false=d+(b::bs).count false := by
      cases b <;> simp <;> omega
    rw [p] at v
    rw [span,List.length_cons,Nat.mul_succ,Int.natCast_add,
      show z-(↑(20*m*bs.length:Nat)+↑(20*m:Nat))=z-↑(20*m:Nat)-↑(span m bs) by unfold span;omega]
    exact v

theorem display (h : Follows x s z q m [] n) (l : 5*d≤n) :
    Cross.view x s z (5*d)=fill q.band d := by
  have t : Cross.view x (s+5) z (fill (input true) d).length=fill (input true) d := by
    apply Cross.see
    intro i v
    rw [Cross.size,show (input true).length=5 from rfl] at v
    rw [fillBit _ _ v,h.2 _ (by unfold span;simp;omega),board,Pulse.base]
    exact congrArg some (decide_eq_decide.mpr (by omega))
  rw [Cross.size,show (input true).length=5 from rfl] at t
  have v := Cross.block x s z 5 (5*d)
  rw [t,h.1,Mode.hold] at v
  exact (congrArg Prod.snd v).symm

theorem tail (z : Int) (u : 0<m) (l : span m bs+5*n≤d) :
    Cross.view (board z m bs) (instant d) (z-↑(span m bs)) (5*n)=
      fill (Mode.label (bs.count false)).band n := by
  have h := after (d:=0) (ready z m bs l) u
  rw [Nat.zero_add] at h
  exact display h (Nat.le_refl _)

end Rule30.TrackSpool.Clear
