import Rule30.TrackFlagSource

/-! A first-delivery contract for a single unedited orbit. The delay can
vary with the command. The monitor itself never computes launch or delivery
times. The last section isolates an early necessary condition. -/
namespace Rule30.TrackFlag.Mount
open TrackBeacon (Word)
open DoubleRelay.Bobbin
open TagRelay.Apex.Beacon.Long (test count)
open Schedule (grant period)
set_option Elab.async false
set_option maxHeartbeats 1800000

variable (a : Mount) (P w : Word) (lag : Nat → Nat)

/-- One possible return window. The extra delay is measured in full periods.
The allowance for d covers the rightmost installed site on every input. -/
def slotOf (t : Nat) :=
  period a.q*(((2*t+a.d)/1048576+1)/period a.q+lag t)+2*a.q

theorem chosen (t : Nat) : Schedule.on a.q (a.slotOf lag t)=true := by
  unfold slotOf Schedule.on
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (show 2*a.q<period a.q by unfold period;omega)]
  exact decide_eq_true rfl

theorem after (t : Nat) : (2*t+a.d)/1048576<a.slotOf lag t := by
  let n := (2*t+a.d)/1048576+1
  have z := Nat.div_add_mod n (period a.q)
  have p := Nat.mod_lt n (show 0<period a.q by unfold period;omega)
  have r : period a.q=2*a.q+1 := rfl
  change _<period a.q*(n/period a.q+lag t)+2*a.q
  rw [Nat.mul_add]
  omega

def route (n : Nat) := ∃t,a.Stop P w t ∧ n=a.slotOf lag t

def waiting (n : Nat) := ∀j,j<n → grant a.q a.x j=false

def Supply := ∀n,a.waiting n → (grant a.q a.x n=true ↔ a.route P w lag n)

variable {a P w lag} {k t n : Nat}

theorem inCone (v : a.Open P w k t) (lag : Nat → Nat) (u : Nat) (l : u≤35) :
    let contactTime := 1048576*a.slotOf lag t+12972+u
    let contactSite := (200:Int)+↑u
    t≤contactTime ∧ contactSite-(contactTime-t:Nat)≤a.contact k t ∧
      a.contact k t≤contactSite+(contactTime-t:Nat) := by
  have w := a.upper (3*(k+0)+1)
  have z := (far v).1
  have d := after a lag t
  unfold contact TrackBeacon.pin
  unfold contact TrackBeacon.pin at z
  simp only [Nat.add_zero] at w z
  dsimp
  omega

theorem late (h : a.route P w lag n) : 65540<n := by
  obtain ⟨t,⟨k,v,_⟩,rfl⟩ := h
  have l := earliest v
  have z := Nat.two_pow_pos (3*k)
  have d := after a lag t
  have e := Nat.le_mul_of_pos_right a.stride z
  have w := a.width
  omega

theorem quiet (h : a.Supply P w lag) (n : Nat) (l : n≤65540) : grant a.q a.x n=false := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have f : a.waiting n := fun j q => ih j q (by omega)
    exact Bool.eq_false_iff.mpr (fun v => Nat.not_lt_of_le l (late ((h n f).mp v)))

theorem received (h : a.Supply P w lag) (m : Nat) :
    (∃n,n<m ∧ grant a.q a.x n=true) ↔ ∃n,n<m ∧ a.route P w lag n := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases e : a.waiting m
    · constructor
      · rintro ⟨j,l,d⟩
        have : j=m := by
          by_cases z : j<m
          · rw [e _ z] at d
            contradiction
          omega
        subst j
        exact ⟨m,l,(h m e).mp d⟩
      rintro ⟨j,l,d⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|z
      · exact ⟨_,l,(h _ e).mpr d⟩
      obtain ⟨i,r,g⟩ := ih.mpr ⟨j,z,d⟩
      exact ⟨i,by omega,g⟩
    have past : ∃n,n<m ∧ grant a.q a.x n=true := by
      apply Classical.byContradiction
      intro z
      exact e (fun j l => Bool.eq_false_iff.mpr (fun d => z ⟨j,l,d⟩))
    obtain ⟨i,l,u⟩ := ih.mp past
    obtain ⟨j,r,d⟩ := past
    exact iff_of_true ⟨j,by omega,d⟩ ⟨i,by omega,u⟩

theorem atStation (h : a.Supply P w lag) (m : Nat) :
    run a.x (1048576*m) 11=true ↔ ∃t,a.Stop P w t ∧ a.slotOf lag t<m := by
  rw [(Schedule.station a.armed m).2]
  change (∃n,n<m ∧ grant a.q a.x n=true) ↔ _
  rw [received h]
  exact ⟨fun ⟨_,b,t,d,u⟩ => ⟨t,d,u ▸ b⟩,fun ⟨t,d,l⟩ => ⟨_,l,t,d,rfl⟩⟩

theorem spotted (h : a.Supply P w lag) (dense : Bool) (start : Nat) :
    (∃t≥start,test count dense a.x t) ↔ ∃t,a.Stop P w t := by
  rw [Schedule.detects a.armed]
  constructor
  · rintro ⟨n,d⟩
    obtain ⟨_,_,t,v,_⟩ := (received h (n+1)).mp ⟨n,by omega,d⟩
    exact ⟨t,v⟩
  rintro ⟨t,v⟩
  obtain ⟨j,_,d⟩ := (received h (a.slotOf lag t+1)).mpr ⟨_,Nat.lt_succ_self _,t,v,rfl⟩
  exact ⟨j,d⟩

end Rule30.TrackFlag.Mount
