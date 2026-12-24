import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixDrive

/-!
A fixed edge of the input cube suffices even if the original contrasting words differ on many bits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def vary (a b : Tape) (i : Nat) : Tape := fun k => if k<i then b k else a k

theorem path (f : Nat → Tape → Bool) (a b : Tape) (n : Nat)
    (w : Often (fun t => f t a≠f t (vary a b n))) :
    ∃i<n,Often (fun t => f t (vary a b i)≠f t (vary a b (i+1))) := by
  induction n with
  | zero =>
    obtain ⟨t,_,e⟩ := w 0
    have q : vary a b 0=a := by funext k;simp [vary]
    rw [q] at e
    contradiction
  | succ n ih =>
    by_cases h : Often (fun t => f t a≠f t (vary a b n))
    · obtain ⟨i,u,v⟩ := ih h
      exact ⟨i,by omega,v⟩
    obtain ⟨s,u⟩ := avoid h
    refine ⟨n,by omega,?_⟩
    intro t
    obtain ⟨r,l,g⟩ := w (s+t)
    refine ⟨r,by omega,?_⟩
    intro j
    exact u r (by omega) (fun d => g (d.trans j))

theorem changed {a b : Tape} {i : Nat} {f : Tape → Bool}
    (w : f (vary a b i)≠f (vary a b (i+1))) :
    Write.Opposite (vary a b (i+1)) (vary a b i) n i := by
  have u : b i≠a i := by
    intro h
    apply w
    apply congrArg f
    funext k
    by_cases l : k=i
    · rw [l,vary,vary,if_neg (by omega),if_pos (by omega),h]
    rw [vary,vary]
    split <;> split <;> first | rfl | omega
  intro k _
  rw [Write.flip]
  by_cases l : k=i
  · rw [l,if_pos rfl,vary,vary,if_pos (by omega),if_neg (by omega)]
    cases c : a i <;> cases d : b i <;> simp [c,d] at u ⊢
  rw [if_neg l,vary,vary]
  split <;> split <;> first | rfl | omega

theorem indexEq {a b : Tape} {n : Nat} (w : ∀i<n,a i=b i)
    (x : Row) (o : Int) (T t : Nat) : index x o T t a n=index x o T t b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [index,index]
    have e := ih (fun i l => w i (by omega))
    rw [e,w n (by omega)]

theorem reorder (f : Bool → Bool) (q : Bool) :
    (f (q ^^ false) ^^ f (q ^^ true))=(f false ^^ f true) := by
  cases q with
  | false => rfl
  | true => exact Bool.xor_comm _ _

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
