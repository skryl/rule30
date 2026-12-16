import Rule30.TrackChimeDividerLoad

/-! An auxiliary one-bit return lane. Alarm and all selector logic
are in the added finite-state layer, not in the binary automaton. -/
namespace Rule30.TrackChime.Divider
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 400000

variable (p : CTS.Program) (w : Word)

def outgoing (j n : Nat) :=
  ring p w (origin p w+j) (link p w (origin p w) (feed p w) j) n

theorem event (j n : Nat) : outgoing p w j n=true →
    ∃i,n=stamp p w i ∧ origin p w+j=Sieve.duration p w i ∧ line p w i=[] := by
  obtain ⟨i,v,_⟩ := covered p w _ _ (seeded p w) (space p w) j
  exact fun a => ⟨i,(first v _ _).mp a⟩

theorem allEvents (i : Nat) (v : line p w i=[]) :
    ∃j,origin p w+j=Sieve.duration p w i ∧ outgoing p w j (stamp p w i)=true := by
  obtain ⟨j,h,e⟩ := full p w _ _ (seeded p w) (space p w) i
  exact ⟨j,e,(first h _ _).mpr ⟨rfl,e,v⟩⟩

/-- Coordinates only convert the triangular circuit back to ordinary
space and time. The auxiliary bit starts at column D+n, tick n+origin+j. -/
def source (t x : Nat) :=
  let n := x-Sieve.rim p w
  decide (Sieve.rim p w≤x ∧ n+origin p w≤t) && outgoing p w (t-(n+origin p w)) n

theorem position (t x : Nat) :
    source p w t x=true ↔ ∃j n,t=n+origin p w+j ∧ x=Sieve.rim p w+n ∧ outgoing p w j n=true := by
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

def receipt (i : Nat) := stamp p w i+Sieve.duration p w i+(Sieve.rim p w+stamp p w i)

theorem observed (t : Nat) :
    echo p w t 0=true ↔ ∃i,t=receipt p w i ∧ line p w i=[] := by
  rw [returnPath]
  constructor
  · rintro ⟨k,v,h,z⟩
    obtain ⟨j,n,l,r,d⟩ := (position p w _ _).mp z
    obtain ⟨i,f,g,b⟩ := event p w _ _ d
    exact ⟨i,by unfold receipt;omega,b⟩
  rintro ⟨i,h,z⟩
  obtain ⟨j,v,b⟩ := allEvents p w i z
  refine ⟨stamp p w i+Sieve.duration p w i,Sieve.rim p w+stamp p w i,h,?_⟩
  exact (position p w _ _).mpr ⟨_,_,by omega,by omega,b⟩

theorem terminal :
    (∃t,echo p w t 0=true) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨i,_,g⟩ := (observed p w t).mp h
    exact ⟨i,g⟩
  rintro ⟨i,g⟩
  exact ⟨_,(observed p w _).mpr ⟨i,rfl,g⟩⟩

theorem repeated (cut : Nat) :
    (∃t,cut≤t ∧ echo p w t 0=true) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,_,h⟩
    exact (terminal p w).mp ⟨t,h⟩
  rintro ⟨i,g⟩
  have f (m : Nat) : m≤stamp p w m := by
    induction m with
    | zero => omega
    | succ m ih => exact Nat.lt_of_le_of_lt ih (later p w m)
  have l := f (i+cut)
  have b := Penta.Observer.stable p p w (n:=i) g (m:=i+cut) (by omega) 0
  exact ⟨receipt p w (i+cut),by unfold receipt;omega,
    (observed p w _).mpr ⟨_,rfl,(Penta.Observer.actual ..).mp b⟩⟩

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem universal :
    (∃t,echo Penta.Fixed.source (Penta.Fixed.input q s) t 0=true) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (terminal Penta.Fixed.source (Penta.Fixed.input q s)).trans (Penta.Fixed.correct q s)

theorem skipped (cut : Nat) :
    (∃t,cut≤t ∧ echo Penta.Fixed.source (Penta.Fixed.input q s) t 0=true) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (repeated Penta.Fixed.source (Penta.Fixed.input q s) cut).trans (Penta.Fixed.correct q s)

end Rule30.TrackChime.Divider
