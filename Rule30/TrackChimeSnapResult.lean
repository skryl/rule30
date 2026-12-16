import Rule30.TrackChimeSnapRoute

/-! An auxiliary one-bit return lane. Alarm and all selector logic
are in the added finite-state layer, not in the binary automaton. -/
namespace Rule30.TrackChime.Snap
open Divider (origin)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 400000

variable (p : CTS.Program) (w : Word)

/-- Coordinates only convert the triangular circuit back to ordinary
space and time. The auxiliary bit starts at column D+n, tick n+origin+j. -/
def source (t x : Nat) :=
  let n := x-Sieve.rim p w
  decide (Sieve.rim p w≤x ∧ n+origin p w≤t) && fire p w (t-(n+origin p w)) n

theorem position (t x : Nat) :
    source p w t x=true ↔ ∃j n,t=n+origin p w+j ∧ x=Sieve.rim p w+n ∧ fire p w j n=true := by
  simp only [source,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨l,h⟩,r⟩
    exact ⟨_,_,by omega,by omega,r⟩
  rintro ⟨j,n,rfl,rfl,r⟩
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  exact ⟨⟨by omega,by omega⟩,r⟩

def echo : Nat → Nat → Bool
  | 0,x => source p w 0 x
  | t+1,x => source p w (t+1) x || echo t (x+1)

theorem returnPath (t x : Nat) : echo p w t x=true ↔
    ∃k v,t=k+v ∧ source p w k (x+v)=true := by
  induction t generalizing x with
  | zero =>
    rw [echo]
    constructor
    · exact fun v => ⟨0,0,rfl,v⟩
    rintro ⟨k,v,l,h⟩
    rwa [show k=0 by omega,show v=0 by omega,Nat.add_zero] at h
  | succ t ih =>
    rw [echo,Bool.or_eq_true,ih]
    constructor
    · rintro (a|⟨k,v,l,h⟩)
      · exact ⟨_,0,rfl,a⟩
      exact ⟨k,v+1,by omega,by rw [show x+(v+1)=x+1+v by omega];exact h⟩
    rintro ⟨k,v,l,h⟩
    by_cases e : v=0
    · rw [show k=t+1 by omega,e,Nat.add_zero] at h
      exact .inl h
    exact .inr ⟨k,v-1,by omega,by rw [show x+1+(v-1)=x+v by omega];exact h⟩


theorem observed (t : Nat) :
    echo p w t 0=true ↔ ∃j n,t=report p w j n ∧ fire p w j n=true := by
  rw [returnPath]
  constructor
  · rintro ⟨k,v,h,z⟩
    obtain ⟨j,n,l,r,d⟩ := (position p w _ _).mp z
    exact ⟨j,n,by unfold report;omega,d⟩
  rintro ⟨j,n,h,z⟩
  refine ⟨n+(origin p w+j),Sieve.rim p w+n,h,?_⟩
  exact (position p w _ _).mpr ⟨_,_,by omega,by omega,z⟩

theorem noEarly (t : Nat) (h : echo p w t 0=true) :
    ∃i,line p w i=[] ∧ time p w i≤t := by
  obtain ⟨j,n,rfl,g⟩ := (observed p w t).mp h
  exact prior p w j n g

theorem repeated (cut : Nat) :
    (∃t,cut≤t ∧ echo p w t 0=true) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,_,h⟩
    obtain ⟨i,g,_⟩ := noEarly p w t h
    exact ⟨i,g⟩
  rintro ⟨i,g⟩
  have e : ∃k,Reached p w k ∧ line p w k=[] :=
    (reachesEnd p w i).elim (fun v => ⟨i,v,g⟩) id
  obtain ⟨k,⟨j,y,h⟩,b⟩ := e
  let n := date p w k+2*cut*Divider.span p w k
  have l := Nat.le_mul_of_pos_right (2*cut) h.1
  refine ⟨report p w j n,by unfold report n;omega,(observed p w _).mpr ⟨j,n,rfl,?_⟩⟩
  rw [fire,y]
  exact terminal h b cut

theorem result :
    (∃t,echo p w t 0=true) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  simpa using repeated p w 0

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem universal :
    (∃t,echo Penta.Fixed.source (Penta.Fixed.input q s) t 0=true) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (result Penta.Fixed.source (Penta.Fixed.input q s)).trans (Penta.Fixed.correct q s)

theorem skipped (cut : Nat) :
    (∃t,cut≤t ∧ echo Penta.Fixed.source (Penta.Fixed.input q s) t 0=true) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (repeated Penta.Fixed.source (Penta.Fixed.input q s) cut).trans (Penta.Fixed.correct q s)

end Rule30.TrackChime.Snap
