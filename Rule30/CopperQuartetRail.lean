import Rule30.CopperQuartetAge

/-! The raw header stays fixed. A common odd clock preserves every moving parse forever and every literal command through the selected one. -/
namespace Rule30.Copper.Quartet
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

variable (q : Socket) (d : Nat) (u : Word)

def reader (o : d%2=1) :=
  TrackSync.stride (Chant.reader q (adapter q d u)) o (age 0 u)

def mounted := Chant.board q (adapter q d u)
def time (j : Nat) := q.period*d*q.strobe u j
def moving (j : Nat) : Row := fun i => frame (mounted q d u) (time q d u j) (i-Chant.base q)
def atSite (j : Nat) := q.clock.tap (j+1)-Chant.base q+↑(time q d u j)
def raw (j : Nat) := run (mounted q d u) (time q d u j) (atSite q d u j)
variable (o : d%2=1)

theorem loaded : Queue.Binary.Loaded (reader q d u o) q.prog :=
  Chant.loaded q (adapter q d u)

theorem actual (j : Nat) : moving q d u j=(reader q d u o).row (q.strobe u j) :=
  funext (Chant.physical q (adapter q d u) _)

theorem simulation (j : Nat) (a : live q.prog u (j+1)) :
    let c := reader q d u o
    let x := moving q d u j
    (∀i w,parse c q.width x i w=true ↔ j=i ∧ w=(state q.prog u j).tape) ∧
      ∃t,0<t ∧ (∀v,Move c (shape q.prog) x v ↔ v=t) ∧
        time q d u j+q.period*d*t=time q d u (j+1) := by
  obtain ⟨_,e,l⟩ := Queue.Binary.reaches (c:=reader q d u o) rfl
    (p:=q.prog) (w:=u) (k:=j) (fun i h => a i (by omega))
  obtain ⟨_,_,t,z,g,h,_⟩ := Queue.Binary.move (loaded q d u o) rfl a
  rw [actual q d u o]
  refine ⟨Queue.Binary.parsed _ e l,t,z,g,?_⟩
  rw [time,time,Socket.strobe,←Nat.mul_add,h]

include o in
theorem literal {j : Nat} (h : j≤q.command) (g : live q.prog u (j+1)) :
    (state q.prog u j).tape.head?=some (raw q d u j) := by
  obtain ⟨a,w,r⟩ : ∃a w,(state q.prog u j).tape=a::w := by
    cases e : (state q.prog u j).tape with
    | nil => exact False.elim (g j (by omega) e)
    | cons a w => exact ⟨a,w,rfl⟩
  have v : age 0 u+q.strobe u j=age j (a::w) := by
    have z := (Queue.Binary.reaches (p:=q.prog) (c:=reader q d u o) (k:=j) (w:=u)
      rfl (fun i l => g i (by omega))).2.1
    rw [r] at z
    exact z
  rw [r,List.head?_cons]
  apply congrArg some
  change a=moving q d u j (q.clock.tap (j+1))
  rw [actual q d u o]
  change a=frame (Chant.seed q (adapter q d u)) (q.clock.P*d*q.strobe u j) (q.clock.tap (j+1))
  have z : ∀i≥q.ray,Chant.seed q (adapter q d u) i=q.clock.row (q.entry (adapter q d u)) i :=
    Chant.rail q _
  rw [Nat.mul_assoc,Ruler.same z _ _ (Coupler.Copy.ordered q h),←q.clock.add,entry _ _ o,
    Nat.add_assoc,←Nat.mul_add,v]
  exact (polarized _ _ _ _ _ o (Nat.lt_succ_of_le h) a w).symm

include o in
theorem strict {j k : Nat} (a : j<k) (g : live q.prog u k) : time q d u j<time q d u k := by
  have e : 0<q.period*d := Nat.mul_pos (Unison.bright _) (by omega)
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨v,b,_,f⟩ := (simulation q d u o k g).2
    have z := Nat.mul_pos e b
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with rfl|t
    · omega
    have c := ih t (fun i h => g i (by omega))
    omega

end Rule30.Copper.Quartet
