import Rule30.TrackQuorumPursuitEscape
import Rule30.DoubleRelayBobbinTrackTwinSource
import Rule30.TwoCM

/-! An unbounded start time and any finite period are allowed.
In fact it suffices to revisit a single fixed column arbitrarily
late. Only eastward jumps are restricted. -/
namespace Rule30.TrackQuorum.Pursuit
open Rotor.Front.Pair.Compass
open Pulse (Word)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def Visits (s : Nat → Int) (a : Int) := ∀n : Nat,∃t,n≤t ∧ s t=a
def Periodic (s : Nat → Int) (start m : Nat) :=
  0<m ∧ ∀u,start≤u → s (u+m)=s u

variable {s : Nat → Int} {a : Int} {start m : Nat}

theorem visits (h : Periodic s start m) : Visits s (s start) := by
  have q (n : Nat) : s (start+m*n)=s start := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,h.2 _ (by omega),ih]
  exact fun n => ⟨_,by have := Nat.le_mul_of_pos_left n h.1;omega,q n⟩

theorem returns (p : CTS.Program) (w : Word) (l : Slow s start) (v : Visits s a)
    (cut : Nat) : ∃u,cut<u ∧ run ((Queue.code p).row w) u (s u)=true := by
  apply Classical.byContradiction
  intro h
  let c := start+cut+1
  have y : Slow s c := fun u b => l u (by unfold c at b;omega)
  have z : Dark ((Queue.code p).row w) s c :=
    fun u b => Bool.eq_false_iff.mpr (fun e => h ⟨u,by unfold c at b;omega,e⟩)
  rcases dichotomy p w y z with g|g
  · obtain ⟨u,b,e⟩ := v (c+(a-Queue.stop p).toNat)
    have := g u (by omega)
    omega
  obtain ⟨n,_,b⟩ := g a
  obtain ⟨u,k,e⟩ := v n
  have := b u k
  omega

theorem periodic (p : CTS.Program) (w : Word) (l : Slow s start)
    (h : Periodic s start m) (cut : Nat) :
    ∃u,cut<u ∧ run ((Queue.code p).row w) u (s u)=true :=
  returns p w l (visits h) cut

theorem universal (M : Two.CM.Table) (b : Two.CM.State) (l : Slow s start)
    (h : Periodic s start m) (cut : Nat) :
    let w := Fixed.input (Two.CM.program M) (Two.CM.start M b)
    let x := Twin.Fixed.row (Two.CM.program M) (Two.CM.start M b)
    (∃u,cut<u ∧ run (Fixed.encoding.row w) u (s u)=true) ∧
    (∃u,cut<u ∧ run x u (s u)=true) :=
  ⟨periodic Fixed.source _ l h cut,periodic Twin.Fixed.program _ l h cut⟩

end Rule30.TrackQuorum.Pursuit
