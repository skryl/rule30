import Rule30.BobbinRelayRailTwentyThreeStrikeEcho

/-! Every primary operand must itself undergo a first exceptional write. Even a contact with a masked output cannot leave the primary operand cycling indefinitely. The first such write depends only on the strictly earlier data. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def toggle (x : Row) (i t : Nat) := (command (sample x i t)).1

structure Turn (k : Nat) (a : Data) (i t : Nat) : Prop where
  changed : toggle (active k a) i t ≠ toggle (idle a) i t
  prior : ∀u<t,toggle (active k a) i u=toggle (idle a) i u

variable {k i t : Nat} {a b : Data}

theorem toggleIdle (a : Data) (i t : Nat) :
    toggle (idle a) i t=(command (reference (false,⟨t%23,by omega⟩))).1 := by
  rw [toggle,normal,Watch.state,(primary _ _).2]

theorem toggleAt (a : Data) (i t : Nat) (d : Fin 23) (e : t%23=d.val) :
    toggle (idle a) i t=(command (reference (false,d))).1 := by
  have eq : (⟨t%23,by omega⟩ : Fin 23)=d := Fin.ext e
  rw [toggleIdle,eq]

theorem toggleReturns (k : Nat) (a : Data) (i t m : Nat) :
    toggle (active k a) i (t+Reset.duration k i*m)=toggle (active k a) i t := by
  have h (j : Int) (l : 1≤j) (u : j≤2) :
      sample (active k a) i (t+Reset.duration k i*m) j=sample (active k a) i t j :=
    returns _ _ i _ _ _ (by omega) (by unfold pin Reset.cut Reset.east;omega)
  rw [toggle,toggle,command,command,h 1 (by decide) (by decide),h 2 (by decide) (by decide)]

theorem turnOf (e : toggle (active k a) i t≠toggle (idle a) i t) :
    ∃u≤t,Turn k a i u := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases w : ∀u<t,toggle (active k a) i u=toggle (idle a) i u
    · exact ⟨t,Nat.le_refl _,e,w⟩
    have q : ∃u<t,toggle (active k a) i u≠toggle (idle a) i u := by
      apply Classical.byContradiction
      intro f
      exact w (fun u l => Classical.byContradiction (fun g => f ⟨u,l,g⟩))
    obtain ⟨u,h,l⟩ := q
    obtain ⟨v,z,p⟩ := ih _ h l
    exact ⟨v,by omega,p⟩

theorem turn (k : Nat) (a : Data) (i : Nat) :
    ∃t,23*k+186*i<t ∧ t≤Reset.limit k i+1 ∧ Turn k a i t := by
  have d : Reset.limit k i+1=3+Reset.duration k i*44 := by
    have h := jump_eq (Reset.bound k i)
    unfold Reset.limit Reset.duration
    omega
  have r : ∃u≤Reset.limit k i+1,toggle (active k a) i u≠toggle (idle a) i u := by
    by_cases e : toggle (active k a) i 3=toggle (idle a) i 3
    · refine ⟨_,Nat.le_refl _,?_⟩
      have h := toggleReturns k a i 3 44
      rw [←d,e] at h
      have g := toggleAt a i (Reset.limit k i+1) 1 (by unfold Reset.limit;change _=1;omega)
      have w : (command (reference (false,3))).1≠(command (reference (false,1))).1 :=
        by decide +kernel
      intro q
      exact w ((toggleAt a i 3 3 rfl).symm.trans (h.symm.trans (q.trans g)))
    exact ⟨3,by omega,e⟩
  obtain ⟨u,l,w⟩ := r
  obtain ⟨t,g,q⟩ := turnOf w
  exact ⟨t,Nat.lt_of_not_ge (fun p =>
    q.changed (congrArg Prod.fst (early k a i t p))),by omega,q⟩

theorem Turn.change (q : Turn k a i t) (h : ∀j<i,a j=b j) : Turn k b i t := by
  have eq (u : Nat) := congrArg Prod.fst (independent u (activated k h))
  have eq' (u : Nat) := congrArg Prod.fst (independent u (sameEast h))
  exact ⟨fun e => q.changed ((eq t).trans (e.trans (eq' t).symm)),
    fun u l => (eq u).symm.trans ((q.prior u l).trans (eq' u))⟩

theorem held (p : ∀u<t,toggle (active k a) i u=toggle (idle a) i u) :
    sample (active k a) i t 0=sample (idle a) i t 0 := by
  induction t with
  | zero => exact same k a _ (by unfold pin;omega)
  | succ t ih =>
    have r := p t (by omega)
    rw [(write _ _ _).1,(write (idle a) _ _).1,ih (fun u l => p u (by omega))]
    exact congrArg (fun v => sample (idle a) i t 0 ^^ v) r

theorem Turn.written (q : Turn k a i t) :
    sample (active k a) i (t+1) 0= !sample (idle a) i (t+1) 0 := by
  rw [(write _ _ _).1,(write (idle a) _ _).1,held q.prior]
  exact (show ∀u v w : Bool,v≠w → (u ^^ v)= !(u ^^ w) by decide) _ _ _ q.changed

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
