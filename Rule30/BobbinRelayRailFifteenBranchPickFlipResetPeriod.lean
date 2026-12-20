import Rule30.BobbinRelayRailFifteenBranchPickFlipResetFeed

/-!
Every eventually periodic program has eventually periodic material.
Changing an arbitrary finite prefix, even across the two different
instruction widths, leaves the two far tails equal after translation
and the appropriate number of Rule 30 ticks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Reset
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 4000000

def distance (f : Program) (j : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => (f j).width+distance f (j+1) r
def spent (f : Program) (j : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => (f j).cost+spent f (j+1) r

theorem totals (f : Program) (j k : Nat) :
    spent f j k+100*k≤distance f j k := by
  induction k generalizing j with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [spent,distance]
    have a := (f j).span
    have z := ih (j+1)
    omega

theorem endStep (f : Program) (j k : Nat) :
    distance f j (k+1)=distance f j k+(f (j+k)).width ∧
    spent f j (k+1)=spent f j k+(f (j+k)).cost := by
  induction k generalizing j with
  | zero => simp [distance,spent]
  | succ k ih =>
    obtain ⟨r,v⟩ := ih (j+1)
    rw [distance,spent,r,v,show j+1+k=j+(k+1) by omega,
      distance,spent]
    simp only [Nat.add_assoc,and_self]

theorem travel (f : Program) (j k i : Nat) (h : 2*spent f j k≤i) :
    feed f j (distance f j k+i)=steps (feed f (j+k)) (spent f j k) i := by
  induction k generalizing j i with
  | zero => simp [distance,spent,steps]
  | succ k ih =>
    rw [spent] at h
    rw [distance,Nat.add_assoc,expose f j,Order.far _ _ _ (by omega),
      spent,Nat.add_comm (f j).cost,steps_add,show j+(k+1)=j+1+k by omega]
    exact shifted (m:=2*spent f (j+1) k) (ih (j+1)) _ _ (by omega)

variable {f : Program} {j k : Nat}

theorem periodic (pos : 0<k) (cycle : ∀ i,f (j+k+i)=f (j+i)) :
    ∃m p,0<p ∧ m+p≤2^(distance f j k+2*spent f j k) ∧ Repeats (feed f j) m p := by
  have z := totals f j k
  have u : feed f (j+k)=feed f j := equal cycle
  apply Rec.recurrence (by omega)
  intro i hi
  rw [travel f j k _ hi,u]

theorem common (pos : 0<k) (cycle : ∀ i,f (j+k+i)=f (j+i)) :
    ∃m p,0<p ∧ ∀ b,Repeats (seed b f) m p := by
  obtain ⟨m,p,hp,_,r⟩ := periodic pos cycle
  let a := distance f 0 j
  let d := spent f 0 j
  have u : Repeats (feed f 0) (a+m+2*d) p := by
    intro i hi
    have y := Rec.window (feed f j) d p (i-a) (by omega)
      (fun _ _ _ => r _ (by omega))
    rw [show i=distance f 0 j+(i-a) by unfold a at *;omega,Nat.add_assoc,
      travel f 0 j _ (by change 2*d≤_;omega),travel f 0 j _ (by change 2*d≤_;omega),
      Nat.zero_add]
    exact y
  exact ⟨37+(a+m+2*d),p,hp,fun _ => joinRepeats u _ 37⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Reset
