import Rule30.DoubleRelayBobbinTrackQuietAnchorAxisBalance

/-! A bounded executable search. Labels are chosen in pairs
before either value of the selected field is supplied. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Axis
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false


private theorem first {v : Nat → Bool} {m : Nat} (e : ∃j≤m,v j=true) :
    Odometer.first v m≤m ∧ v (Odometer.first v m)=true := by
  obtain ⟨l,b,h⟩ := Odometer.first_spec v m
  refine ⟨l,?_⟩
  cases t : v (Odometer.first v m)
  · obtain ⟨j,a,r⟩ := e
    have d := h t
    rcases Nat.eq_or_lt_of_le a with u|u
    · rw [d,←u,r] at t
      contradiction
    have z : v j=false := b j (by omega)
    exact False.elim (Bool.false_ne_true (z.symm.trans r))
  rfl

def check (n : Nat) (f : Paint) (j : Nat) :=
  decide (2^(n+1)≤8*((n+1)*(labels n f j).length))

def phase (n p : Nat) (f : Nat → Paint) :=
  Odometer.first (fun i => (List.range (n+1)).any (check n (f i))) (2*p)

def field (n : Nat) (f : Paint) := Odometer.first (check n f) n

theorem choose (n : Nat) {p : Nat} {f : Nat → Paint} (s : Sweep f) (a : Anti f p) :
    let i := phase n p f
    let j := field n (f i)
    i≤2*p ∧ j≤n ∧ Rich n (f i) j := by
  let v := fun i => (List.range (n+1)).any (check n (f i))
  obtain ⟨i,h,j,b,e⟩ := abundant n s a
  have d : v i=true := List.any_eq_true.mpr ⟨j,List.mem_range.mpr b,decide_eq_true e⟩
  obtain ⟨t,u⟩ := first (v:=v) ⟨i,h,d⟩
  obtain ⟨k,l,r⟩ := List.any_eq_true.mp u
  have m : k≤n := Nat.le_of_lt_succ (List.mem_range.mp l)
  obtain ⟨z,c⟩ := first (v:=check n (f (phase n p f))) ⟨k,m,r⟩
  refine ⟨t,z,?_⟩
  unfold Rich
  exact of_decide_eq_true c

theorem unique (n : Nat) (f : Paint) (j : Nat) : (labels n f j).Nodup :=
  List.Pairwise.filter _ (distinct n)

theorem pair {n j : Nat} {f : Paint} {w : Word} (h : w∈labels n f j) :
    w.length=n ∧ ∀b,f (put b j w)=b := by
  obtain ⟨u,e⟩ := List.mem_filter.mp h
  obtain ⟨v,t⟩ := Bool.and_eq_true _ _ |>.mp e
  refine ⟨(mem n w).mp u,?_⟩
  intro b
  cases b
  · exact (show ∀x : Bool, (!x)=true → x=false by decide) _ v
  exact t

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Axis
