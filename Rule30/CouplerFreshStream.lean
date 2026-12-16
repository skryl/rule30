import Rule30.CouplerFreshLine

/-! The preparations nest. A single initial western row suffices for
an entire sequence of requested deep reads and subsequent writes.
No periodicity claim is made for that infinite input stream. -/
namespace Rule30.Coupler.Fresh
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Echo (Has West Segment Runs route)
open Duo (live)
open Triple (passes)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x y z p q : Row} {i j : Int} {w m n k r s t u : Nat} {a b c d e f v h : Bool}
open Archive (frame Ready alive TraceAt retained horizon)
open Archive.Socket (Shared mount warm started span fork)
open Quick.Seven.Library.Steer.Back (repair)

open Archive.Pickup (Belt turn)
open Archive (budget distinct inside advanceBy)

variable {α β γ δ : Bool} {o l : Nat}

variable {op : Op} {D : Data}

abbrev Plan := Nat → Op
noncomputable def chain (A : State) (p : Plan) : Nat → State
  | 0 => A
  | n+1 => Classical.choose (step (chain A p n) (p n))

variable {A B : State} {plan : Plan}

theorem nextTurn (A : State) (p : Plan) (n : Nat) :
    Follows (chain A p n) (chain A p (n+1)) (p n) := by
  rw [chain]
  exact Classical.choose_spec (step ..)

theorem increases (A : State) (p : Plan) (l : n≤m) :
    (chain A p n).bound+403*(m-n)≤(chain A p m).bound := by
  induction m with
  | zero => rw [show n=0 by omega];omega
  | succ m ih =>
    by_cases q : n=m+1
    · rw [q];omega
    have g := (nextTurn A p m).2.2.grow
    have j := ih (by omega)
    omega

theorem keptFrom (A : State) (p : Plan) (l : n≤m) :
    Near (chain A p n).row (chain A p m).row (chain A p n).bound := by
  induction m with
  | zero =>
    rw [show n=0 by omega]
    exact fun _ _=>rfl
  | succ m ih =>
    by_cases q : n=m+1
    · rw [q];exact fun _ _=>rfl
    have g := increases A p (show n≤m by omega)
    intro i j
    rw [ih (by omega) _ j,(nextTurn A p m).1 i (by omega)]

noncomputable def stream (A : State) (p : Plan) : Row :=
  fun i=>(chain A p (-i).toNat).row i

theorem initial (A : State) (p : Plan) (n : Nat) :
    Near (chain A p n).row (stream A p) (chain A p n).bound := by
  intro i l
  unfold stream
  by_cases f : n≤(-i).toNat
  · exact keptFrom A p f i l
  have g := increases A p (show 0≤(-i).toNat by omega)
  exact (keptFrom A p (show (-i).toNat≤n by omega) i (by omega)).symm

def evaluate (d : Data) (p : Plan) : Nat → Data
  | 0 => d
  | n+1 => (p n).out (p n).value

def Play (x : Row) (d : Data) (p : Plan) (T S : Nat → Nat) (k : Nat) :=
  ∃n t,T (k+1)=T k+elapsed n t ∧ S (k+1)=S k+shift n ∧
    Hit (aim x (T k) (S k)) (evaluate d p k) (p k) n t

noncomputable def times (A : State) (p : Plan) (n : Nat) := (chain A p n).tick
noncomputable def offsets (A : State) (p : Plan) (n : Nat) := (chain A p n).offset

theorem play (A : State) (p : Plan) (n : Nat) :
    Play (stream A p) A.data p (times A p) (offsets A p) n := by
  have eq : evaluate A.data p n=(chain A p n).data := by
    cases n with
    | zero => rfl
    | succ n => exact (nextTurn A p n).2.1.symm
  unfold Play
  rw [eq]
  exact (nextTurn A p n).2.2.copy (initial A p _)

theorem Play.facts {T S : Nat → Nat} (h : Play x D plan T S n) :
    T n+241≤T (n+1) ∧ S n+162≤S (n+1) ∧
    Is (aim x (T (n+1)) (S (n+1))) (evaluate D plan (n+1)) := by
  obtain ⟨k,t,e,f,z⟩ := h
  refine ⟨by unfold elapsed at e;omega,by unfold shift at f;omega,?_⟩
  rw [e,f,later,finishAt]
  exact z.value.2.2

noncomputable def finite (A : State) (p : Plan) (n : Nat) : Row :=
  fun i=>if -((chain A p n).bound:Int)≤i then stream A p i else false

theorem finitePlay (A : State) (p : Plan) (h : k<n) :
    Play (finite A p n) A.data p (times A p) (offsets A p) k := by
  have eq : evaluate A.data p k=(chain A p k).data := by
    cases k with
    | zero => rfl
    | succ k => exact (nextTurn A p k).2.1.symm
  unfold Play
  rw [eq]
  apply Event.copy (nextTurn A p k).2.2
  intro i g
  have r := increases A p (show k+1≤n by omega)
  rw [finite,if_pos (by omega)]
  exact initial A p _ i g

end Rule30.Coupler.Fresh
