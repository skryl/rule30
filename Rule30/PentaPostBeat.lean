import Rule30.PentaPostMeasure
import Rule30.PentaVeilUniversal
import Rule30.TrackHeartbeatUnique

/-! On one fixed Queue panel, any two different positive lengths
identified by the end flags give two different frame ages.
TrackHeartbeat then allows sparse disruptions of a periodic trace
on at most one of those two installations. -/
namespace Rule30.Penta.Post.Beat
set_option Elab.async false
open Rotor.Front.Pair.Compass.Queue (Panel)
open TrackHeartbeat (Carries Ordered Sparse Near)
open Veil.Boot (request seek last)

def Loaded (q : Panel) (x : Row) (n : Nat) :=
  (∃s,x=q.stream s) ∧ ∀j<n,request q x (seek j)=Veil.Boot.last n j

def Noisy (x : Row) (i : Int) :=
  ∀(f : Nat → Nat),Ordered f → Sparse f →
  ∀p,0<p → ∀W T, ∃t,T≤t ∧ run x (t+p) i≠run x t i ∧ ¬Near f t W

variable {q : Panel} {x y : Row} {m n : Nat} {i : Int}

theorem flags (q : Panel) (w : List Bool) :
    Loaded q (Veil.Boot.board q w) w.length := by
  refine ⟨⟨_,rfl⟩,?_⟩
  intro j l
  rw [request,Veil.Boot.offset,Veil.Boot.size_start,Nat.add_sub_cancel]
  exact Veil.Boot.signal q w j l

theorem distinct (a : Loaded q x m) (b : Loaded q y n) (p : 0<m) (l : m<n) : x≠y := by
  intro e
  have r := a.2 (m-1) (by omega)
  rw [e,b.2 _ (by omega),Veil.Boot.last,Veil.Boot.last,decide_eq_false (by omega),decide_eq_true (by omega)] at r
  contradiction

theorem only (a : Loaded q x m) (b : Loaded q y n) (u : Carries x i) (v : Carries y i) :
    x=y := by
  obtain ⟨⟨s,rfl⟩,_⟩ := a
  obtain ⟨⟨t,rfl⟩,_⟩ := b
  rw [q.fromSeed] at u v
  have z := TrackHeartbeat.Carries.unique q.e.start u.absolute v.absolute
  have e : q.P*s=q.P*t := by omega
  rw [Nat.eq_of_mul_eq_mul_left (q.e.positive _) e]

theorem noise (h : ¬Carries x i) : Noisy x i := by
  intro f a b p k W T
  apply Classical.byContradiction
  intro g
  apply h
  exact ⟨f,p,W,T,a,b,k,fun t l v => Classical.byContradiction fun z => g ⟨t,l,v,z⟩⟩

theorem unsettled (h : Noisy x i) (p : Nat) (u : 0<p) (T : Nat) :
    ∃t,T≤t ∧ run x (t+p) i≠run x t i := by
  let s (n : Nat) := 8^n
  have a : Ordered s := fun _ _ l => Nat.pow_le_pow_right (by decide) l
  have b : Sparse s := ⟨1,fun j => by
    rw [Nat.mul_one];exact Nat.pow_le_pow_right (by decide) (Nat.le_succ j)⟩
  obtain ⟨t,k,r,_⟩ := h s a b p u 0 T
  exact ⟨t,k,r⟩

theorem pair (a : Loaded q x m) (b : Loaded q y n) (p : 0<m) (l : m<n) (i : Int) :
    Noisy x i ∨ Noisy y i := by
  by_cases g : Carries x i
  · exact .inr (noise (fun f => distinct a b p l (only a b g f)))
  exact .inl (noise g)

end Rule30.Penta.Post.Beat
