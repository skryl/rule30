import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChain

/-!
A depth parameter specifies one finite patch before launch.
All its debit stages are sampled in the same autonomous Rule 30 spacetime.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

variable {x s : Tape} {n B i j r k : Nat} {f : Tape → Tape}

/-- Add one bridge by applying the same phase to every input. Only the
initial finite patch is changed. The recursion has no test on the data. -/
def build (f : Tape → Tape) (n : Nat) : Nat → Tape → Tape
  | 0,s => f s
  | k+1,s => Double.prepare (steps (build f n k (seed 1)) 28) (n+21796*(k+1)) 181 s

def Supports (f : Tape → Tape) (n B i j : Nat) :=
  ∀s, Reread.Ready (f s) n (B+i) j false s

def base (B r : Nat) := B+1172*r
def stop (n r : Nat) := n+21796*r

theorem before (l : min j r ≤ i) :
    min j (r+1) ≤ i ↔ Rear.cost (j-r) ≤ i-min j r := by
  by_cases h : j≤r
  · rw [Nat.sub_eq_zero_of_le h];simp [Rear.cost];omega
  obtain ⟨c,e⟩ := Nat.exists_eq_succ_of_ne_zero (show j-r≠0 by omega)
  rw [e];simp [Rear.cost];omega

def level (B r : Nat) := B+1171*r
def value (i j r : Nat) := i+(r-j)

/-- In this reference frame the front grows once the rear is empty.
The physical representation is valid even beyond the first underflow
of the alternative subtraction convention. -/
theorem funded (p : Supports f n B i j) (r : Nat) (s : Tape) :
    Reread.Ready (build f n r s) (stop n r) (level B r+value i j r) (j-r) false s := by
  induction r generalizing s with
  | zero =>
    simp only [build,stop,level,value,Nat.mul_zero,Nat.add_zero,Nat.zero_sub,Nat.sub_zero]
    exact p s
  | succ r ih =>
    have z : behind 1+update (j-r) 1+111=181+((j-r)-1) := by
      cases j-r <;> simp [behind,update] <;> omega
    have e := adapter (ih (seed 1)) (r:=181) (by omega) s
    rw [z,Nat.add_sub_cancel_left] at e
    rw [build,show n+21796*(r+1)=stop n r+21796 by unfold stop;omega,
      show stop n (r+1)=stop n r+21796 by unfold stop;omega,
      show level B (r+1)+value i j (r+1)=
          level B r+914+76*1+credit (value i j r) (j-r)+181 by
        unfold level value credit
        by_cases h : j≤r
        · rw [Nat.sub_eq_zero_of_le h];simp;omega
        rw [show (j-r==0)=false by simp;omega];simp;omega,
      show j-(r+1)=j-r-1 by omega]
    exact e

theorem admitted (p : Supports f n B i j) (l : min j r ≤ i) (s : Tape) :
    Reread.Ready (build f n r s) (stop n r) (base B r+(i-min j r)) (j-r) false s := by
  rw [show base B r+(i-min j r)=level B r+value i j r by unfold base level value;omega]
  exact funded p r s

theorem restored (x s : Tape) (n t q : Nat) (h : q<n+130) :
    steps (Double.prepare (steps x 28) n 181 s) (t+2715) q=steps x t q := by
  have e : ∀u<n+130, Double.prepare (steps x 28) n 181 s u=
      passes (steps x 28) (15*181+28) u := fun _ hu => if_pos hu
  rw [through e _ _ h,show 15*181+28=28+2715 by decide,passes_add,reverse_cancel,
    Nat.add_comm,steps_add,cancel]

/-- All earlier phases, for all forward times on their visible rays. -/
theorem nested (f : Tape → Tape) (n r k t q : Nat) (h : q<21926) (s : Tape) :
    steps (build f n (r+k) s) (t+2715*k) (stop n r+q)=
      steps (build f n r (if k=0 then s else seed 1)) t (stop n r+q) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [←Nat.add_assoc,build,Nat.mul_succ 2715,←Nat.add_assoc t,restored _ _ _ _ _
      (by unfold stop;omega),ih]
    simp

def row (f : Tape → Tape) (n k : Nat) :=
  Double.config (build f n k (layout material)) (stop n k)

def see (y : Row) (k r t q : Nat) :=
  let u := t+2715*(k-r)
  Rule30.run y u ((u:Int)+21796*↑(k-r : Nat)+407-↑q)

def tailAt (k r : Nat) := if k-r=0 then layout material else seed 1

theorem sight (f : Tape → Tape) (n t q : Nat) (u : r≤k) (h : q<21926) :
    see (row f n k) k r t q=
      steps (build f n r (tailAt k r)) t (stop n r+q) := by
  have p := nested f n r (k-r) t q h (layout material)
  rw [show r+(k-r)=k by omega] at p
  rw [see,row,Double.translate,tailAt,←p,←run_eq]
  dsimp only [atTime,Cascade.frame,stop]
  congr 1 <;> omega

theorem periodic (p : Supports f n B i j) (k m d : Nat) :
    row f n k (-↑(1543+1687*m+d : Nat))=Repeat.unscan Double.phase material d :=
  Choice.common (funded p k (layout material)) m d

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
