import Rule30.DoubleRelayBobbinTrackSevenSpareRoles
import Rule30.DoubleRelayBobbinTrackSevenSpareScript

/-! A single local failure interval after any ordered service of the
source's phase roles. Only enabled contacts are constrained. -/
namespace Rule30.TrackChime.Seven.Spare
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open ForwardLoom.B75.Diagonal (data enable agrees)
open Wheel (Phase phase date)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 2000000
open Wheel (Runs pairHits Gridded trace receive)

variable {a b i j start lo hi : Nat} {p q : Nat → Prop}
    {F : Nat → Nat → Prop} {x : Row} {H : Prop}

theorem Often.forward (h : Often a b p) (g : Runs a b p q F) (ne : a≠b) : Often a b q := by
  have grow (n : Nat) : ∃i j k l,Match a b p i j ∧ F i k ∧ F j l ∧ n≤k := by
    induction n with
    | zero =>
      obtain ⟨i,j,_,m⟩ := h 0
      obtain ⟨k,v⟩ := g.total _ m.1.1
      obtain ⟨l,w⟩ := g.total _ m.1.2.2.1
      exact ⟨i,j,k,l,m,v,w,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨i,j,k,l,m,u,v,hk⟩ := ih
      have t := g.order u v m.1.2.1
      have y := (g.agree u).2.2.1.mp m.2.1
      have z := (g.agree v).2.2.2.mp m.2.2
      obtain ⟨w,r,s,e⟩ := h (j+1)
      obtain ⟨f,c⟩ := g.total _ e.1.1
      obtain ⟨d,b⟩ := g.total _ e.1.2.2.1
      have := g.order v c s
      exact ⟨w,r,f,d,e,c,b,by omega⟩
  intro n
  obtain ⟨i,j,k,l,m,u,v,hk⟩ := grow n
  obtain ⟨w,r,s,_,e⟩ := m.span g ne u v
  exact ⟨w,r,Nat.le_trans hk s,e⟩

/-- After cold start, constrain the requested bits outside [lo,hi].
Inside, the observed highs can be arbitrary except for a right-role
high followed by a left-role high. Silence always suffices. -/
structure Local (a b : Nat) (x : Row) (p : Nat → Prop) (start lo hi : Nat) : Prop where
  cold : ∀n,enable x n=true → data x n=true → start≤Wheel.date n
  outside : ∀n,enable x n=true → start≤Wheel.date n → (Wheel.date n<lo ∨ hi<Wheel.date n) →
    (data x n=true ↔ p (Wheel.date n))
  clean : ∀i j,lo≤Wheel.date i → Wheel.date i<Wheel.date j → Wheel.date j≤hi →
    enable x i=true → enable x j=true → data x i=true → data x j=true → Wheel.date i%7=b → Wheel.date j%7=a → False

def serviceTrace (x : Row) (p : Nat → Prop) (start lo hi t : Nat) :=
  start≤t ∧ if t<lo ∨ hi<t then p t else Wheel.trace (data x) t

theorem Local.model (z : Local a b x p start lo hi) (g : Armed (pair a b) x)
    (grid : Gridded p) :
    ∃q,Burst a b p q start lo hi ∧ Gridded q ∧ Wheel.Supplies x q := by
  have high (i : Nat) (h : data x i=true) : enable x i=true := by
    rw [sampled g] at h
    exact (Bool.and_eq_true _ _).mp h |>.1
  refine ⟨serviceTrace x p start lo hi,⟨fun _ h => h.1,?_,?_⟩,?_,?_⟩
  · intro t s v
    simp only [serviceTrace,s,if_pos v,true_and]
  · rintro i j y l w ⟨_,u⟩ ⟨_,v⟩
    rw [if_neg (by omega)] at u v
    obtain ⟨k,m,rfl⟩ := u
    obtain ⟨r,n,rfl⟩ := v
    exact z.clean k r y l w (high _ m) (high _ n) m n
  · rintro t ⟨_,h⟩
    split at h
    · exact grid _ h
    obtain ⟨m,_,rfl⟩ := h
    unfold Wheel.date
    omega
  intro n e
  unfold serviceTrace
  by_cases l : start≤Wheel.date n
  · rw [and_iff_right l]
    split
    · exact z.outside n e l (by assumption)
    exact (Wheel.mark _ _).symm
  exact iff_of_false (fun h => l (z.cold n e h)) (fun h => l h.1)

theorem local_alarm (ne : a≠b) (safe : pairHits a b p → H) (retry : H → Often a b p)
    (g : Armed (pair a b) x) (r : Runs a b p q F) (grid : Gridded q)
    (z : Local a b x q start lo hi) (dense : Bool) :
    ((∃t,test count dense x t) ↔ H) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔ H) := by
  obtain ⟨w,v,l,e⟩ := z.model g grid
  obtain ⟨u,y,h⟩ := receive l e
  rw [detected g y,repeats g y,recognized ne,h,
    v.valid ne (fun a => safe ((r.exact ne).mp a)) (fun a => (retry a).forward r ne)]
  exact ⟨Iff.rfl,Iff.rfl⟩

open DoubleRelay.Bobbin.Track.Latch

theorem local_script {n : Nat} (m : Fin n → Two.Instr (Fin n)) (c : Two.Config (Fin n))
    {lit : Bool} (g : Armed (receiver lit) x)
    (r : Runs (Duo.left lit) (Duo.right lit) (Wheel.highs m c lit) q F)
    (grid : Gridded q) (z : Local (Duo.left lit) (Duo.right lit) x q start lo hi)
    (dense : Bool) :
    ((∃t,test count dense x t) ↔ Halts (Two.step m) (Two.stopped m) c) ∧
    ((∃j,∀k,j≤k → test count dense x (1048576*k+15679)) ↔
      Halts (Two.step m) (Two.stopped m) c) :=
  local_alarm (by cases lit <;> decide)
    (Wheel.criterion Edge.Script.tuned (Edge.Script.correct m c) (Edge.Script.last m c) lit).mp
    (often Edge.Script.tuned (Edge.Script.correct m c) (Edge.Script.last m c) lit)
    g r grid z dense

end Rule30.TrackChime.Seven.Spare
