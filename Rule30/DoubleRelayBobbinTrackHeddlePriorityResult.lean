import Rule30.DoubleRelayBobbinTrackHeddlePriorityRead

/-! The earliest zero controls every subsequent reported result.
Every active test is of the actual transported value at site 8. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Priority
set_option Elab.async false

variable {v : Data} {i j : Fin 4}

theorem select (v : Data) : v=(fun _ => true) ∨ ∃j, Live v j ∧ v j=false := by
  by_cases a : v 0=true
  · by_cases b : v 1=true
    · by_cases c : v 2=true
      · by_cases d : v 3=true
        · left
          funext k
          rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;> assumption
        right
        refine ⟨3,?_,by simpa using d⟩
        intro k u
        rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> assumption
      right
      refine ⟨2,?_,by simpa using c⟩
      intro k u
      rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> assumption
    right
    exact ⟨1,fun k u => by rw [show k=0 by omega];exact a,by simpa using b⟩
  exact .inr ⟨0,fun k u => by omega,by simpa using a⟩

theorem first (g : Live v j) (e : v j=false) (n : Nat) :
    Fire v n ↔ turn j<n := by
  constructor
  · rintro ⟨i,d,f,u⟩
    have z : i=j := by
      by_cases a : i.val<j.val
      · exact Bool.noConfusion (f.symm.trans (g i a))
      by_cases b : j.val<i.val
      · exact Bool.noConfusion (e.symm.trans (d j b))
      omega
    exact z ▸ u
  exact fun u => ⟨j,g,e,u⟩

theorem test (east : Row) (g : Live v j) :
    run (board east v) (11*(turn j+1)) 2= !v j := by
  obtain ⟨a,b,c⟩ := contact east v j g
  rw [Settle.two (ready east v) (by have := bounds j;omega) a]
  change (_ && !_) = _
  rw [show run (board east v) (11*turn j) 4=true from b,
    show run (board east v) (11*turn j) 8=v j from c,Bool.true_and]

theorem output (east : Row) (v : Data) (n : Nat) :
    run (board east v) (11*n) 2=true ↔ Fire v n := by
  by_cases l : n<8
  · rw [early _ _ (by omega)]
    have f : Hold.out false (11*n)=false := by
      rw [Hold.out,show 11*n%11=0 by omega]
      rfl
    rw [f]
    constructor
    · intro g;contradiction
    rintro ⟨j,_,_,a⟩
    have := bounds j
    omega
  have h := ready east v
  rcases select v with rfl|⟨j,g,e⟩
  · constructor
    · intro u
      have a := (forever east).cycle n
      have q := a.result.1
      rw [←run_add,show 2772+11*n=11*(252+n) by omega] at q
      have t := Settle.latch h (by omega : 7≤n) (by omega : n≤252+n) u
      exact Bool.noConfusion (q.symm.trans t)
    rintro ⟨j,_,f,_⟩
    contradiction
  rw [first g e]
  constructor
  · intro a
    apply Nat.lt_of_not_ge
    intro p
    have t := Settle.latch h (by omega : 7≤n) p a
    exact Bool.noConfusion ((contact east v j g).1.symm.trans t)
  intro a
  have u := test east g
  rw [e,Bool.not_false] at u
  exact Settle.latch h (by have := bounds j;omega) a u

theorem profile (east : Row) (v : Data) (n : Nat) (l : 8≤n) :
    Settle.Profile (board east v) n (mode v n) := by
  obtain ⟨s,g⟩ := Settle.profile (ready east v) l
  have a := (g 0 (by decide)).1
  rw [Nat.add_zero] at a
  have b := (g 11 (by decide)).1
  rw [show 11*n+11=11*(n+1) by omega] at b
  have y := output east v n
  have z := output east v (n+1)
  rw [a] at y
  rw [b] at z
  rw [mode]
  cases s
  · rw [if_neg (mt y.mpr (by decide)),if_neg (mt z.mpr (by decide))]
    exact g
  · rw [if_neg (mt y.mpr (by decide)),if_pos (z.mp (by decide))]
    exact g
  rw [if_pos (y.mp (by decide))]
  exact g

theorem partialTrace (east : Row) (v : Data) (n t : Nat) (l : t<11) :
    run (board east v) (11*n+t) 2=(Settle.reg (mode v n)).testBit t := by
  by_cases h : 8≤n
  · exact (profile east v n h t (by omega)).1
  have q (j : Nat) (a : j≤8) : ¬Fire v j := by
    rintro ⟨i,_,_,p⟩
    have := bounds i
    omega
  rw [early _ _ (by omega),mode,if_neg (q n (by omega)),if_neg (q (n+1) (by omega)),
    Hold.out,show (11*n+t)%11=t by omega]
  rfl

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Priority
