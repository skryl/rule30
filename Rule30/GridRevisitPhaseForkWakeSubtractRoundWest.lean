import Rule30.GridRevisitPhaseForkWakeSubtractRoundPeriod

/-!
Realizing any ultimately periodic diagonal tape gives an ultimately
periodic spatial row. The same western period and phase support both
initial controls and any eastern continuation of the repeating program.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Round
open LampStop.Borrow
open LampStop.Borrow.Triple
open LampStop.Borrow.Triple.Chain
open Diagonal (Digit Tape)
open Diagonal.Packets (recover)
set_option maxHeartbeats 2400000

variable {u v : Tape} {b p a q : Nat}

theorem Repeats.backward (h : Repeats u b p) (n : Nat) : Repeats (recover u n) b p := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro t l
    rw [recover,inward_at,inward_at,show t+p+1=t+1+p by omega,ih t l,ih (t+1) (by omega)]

theorem Repeats.determined (h : Repeats u b p) (g : Repeats v b p) (l : 0<p)
    (e : pack u (b+p)=pack v (b+p)) : u=v := by
  funext t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases z : t<b+p
    · rw [←pack_get u (b+p) t (by simpa),←pack_get v (b+p) t (by simpa)]
      exact List.getElem_of_eq e _
    rw [←Nat.sub_add_cancel (by omega : p≤t),h (t-p) (by omega),g (t-p) (by omega),ih _ (by omega)]

def Cycles (u : Tape) (a q : Nat) := ∀k,a≤k → recover u (k+q)=recover u k

theorem spatial (h : Repeats u b p) (l : 0<p) :
    ∃a q,0<q ∧ a+q≤4^(b+p) ∧ Cycles u a q := by
  have bound (k : Nat) : encodeDigits (pack (recover u k) (b+p))<4^(b+p) := by
    simpa using bounded (pack (recover u k) (b+p))
  obtain ⟨i,j,f,w,g⟩ := Cascade.duplicate _ _ bound
  have e := (h.backward i).determined (h.backward j) l (injective (by simp) g)
  refine ⟨i,j-i,by omega,by omega,?_⟩
  intro k z
  rw [show k+(j-i)=j+(k-i) by omega,Drum.shifts,←e,←Drum.shifts,
    Nat.add_sub_of_le z]

theorem Cycles.western (h : Cycles u a q) (j i : Int) (l : i<j-2*↑a) :
    Drum.western j u (i-2*↑q)=Drum.western j u i := by
  let k := (j-1-i).toNat/2
  have e := Drum.pair j u (k+q)
  rw [h k (by unfold k;omega),←Drum.pair j u k,Prod.mk.injEq] at e
  by_cases b : i=j-1-2*k
  · rw [show i-2*↑q=j-1-2*↑(k+q:Nat) by omega,b];exact e.2
  have c : i=j-2-2*k := by unfold k at *;omega
  rw [show i-2*↑q=j-2-2*↑(k+q:Nat) by omega,c]
  exact e.1

theorem fixed (r : List Job) : ∃a q : Nat,0<q ∧ a+q≤4^(4^(ticks r)) ∧
    ∀j i : Int,i<j-2*↑a → ∀(x y : Row) (c d : Bool),
      mount j x c r (i-2*↑q)=mount j y d r i := by
  obtain ⟨b,p,h,l,g⟩ := periodic r
  obtain ⟨a,q,f,w,e⟩ := spatial g h
  refine ⟨a,q,f,Nat.le_trans w (Nat.pow_le_pow_right (by decide) l),?_⟩
  intro j i hi x y c d
  rw [mount,mount,if_pos (by omega),if_pos (by omega),e.western j i hi]

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Round
