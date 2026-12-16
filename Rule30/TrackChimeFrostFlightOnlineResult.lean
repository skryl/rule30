import Rule30.TrackChimeFrostFlightOnlineHistory

/-! Exactly one report on halting and none otherwise. The finite
witness includes the physical travel cost of every sampled flight.
The proof concerns an external reader, not a fixed binary alarm. -/
namespace Rule30.TrackChime.Frost.Flight.Online
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

open HiddenTile.Ivy.Fifo (line)

variable (p : CTS.Program) (w : Word)

theorem provenance (c : Nat) (h : Report p (seed w) c) :
    ∃i,Good p w i ∧ line p w i=[] ∧ age w+c=3*unitAt i := by
  obtain ⟨i,q,n,b,s,g,v⟩ := h
  obtain ⟨e,t⟩ := sound _ _ _ _ _ g
  subst q n
  have d := decision (atStart _ _ _) v
  rw [compare,if_pos rfl] at d
  have y : line p w i=[] := by cases z : line p w i <;> simp [z] at d ⊢
  refine ⟨i,g,y,?_⟩
  have z := (gap _ _ _ _ (atStart _ _ _) v).2
  have f := atStart p w i
  rw [y] at f
  simp only [At,Snap.beginTime,Snap.pack,Nat.add_zero,Nat.one_mul] at f
  omega

theorem live (j : Nat) (h : Good p w j) (i : Nat) (l : i<j) : line p w i≠[] := by
  have a (k : Nat) (q : Mark) (n : Nat) (g : State p (seed w) k q n) : i<k → line p w i≠[] := by
    induction g with
    | initial => omega
    | @step k q n b c s r d y m g t v _ _ _ ih =>
      intro l
      by_cases u : i=k
      · subst i
        obtain ⟨e,f⟩ := sound _ _ _ _ _ g
        subst q n
        have z := decision (atStart _ _ _) t
        intro h
        rw [v,h,List.head?_nil] at z
        contradiction
      exact ih (by omega)
  exact a _ _ _ h l

theorem unique (c d : Nat) (a : Report p (seed w) c) (b : Report p (seed w) d) : c=d := by
  obtain ⟨i,g,x,e⟩ := provenance _ _ _ a
  obtain ⟨j,h,y,f⟩ := provenance _ _ _ b
  by_cases l : i<j
  · exact (live _ _ _ h _ l x).elim
  by_cases u : j<i
  · exact (live _ _ _ g _ u y).elim
  rw [show i=j by omega] at e
  omega

theorem correct :
    (∃c,Report p (seed w) c) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨i,_,e,_⟩ := provenance _ _ _ h
    exact ⟨i,e⟩
  rintro ⟨i,e⟩
  change line p w i=[] at e
  have k (j : Nat) : Good p w j ∨ ∃m,Good p w m ∧ line p w m=[] := by
    induction j with
    | zero => exact .inl (initial _ _)
    | succ j ih =>
      rcases ih with h|h
      · by_cases y : line p w j=[]
        · exact .inr ⟨j,h,y⟩
        exact .inl (advance _ _ j h y)
      exact .inr h
  obtain ⟨m,h,y⟩ := (k i).elim (fun v => ⟨i,v,e⟩) id
  obtain ⟨b,c,s,r,t⟩ := meet _ _ _ _ (atStart p w m)
  have a := atStart p w m
  rw [y] at a
  have j := empty a t
  subst r
  exact ⟨c,m,_,_,b,s,h,t⟩

theorem arrival (n s : Nat) (h : breaks (seed w) n s) :
    n+s/2+1≤2*n+age w := by
  obtain ⟨i,k,e,l,z⟩ := stamp w n
  have d := (z s).2.mp h
  have a := (Odometer.first_spec (singleton.delta i) (singleton.B i)).1
  change singleton.distance i≤2*2^i at a
  have b := Nat.le_mul_of_pos_right (2^i) (show 0<k by omega)
  have := Nat.two_pow_pos i
  unfold depth at d
  omega

theorem physical (c : Nat) :
    ∀n,n≤c → ∃s,breaks (seed w) n s ∧ n+s/2+1≤2*c+age w := by
  intro n l
  obtain ⟨_,_,_,_,h⟩ := stamp w n
  have g := (h _).2.mpr rfl
  have := arrival _ _ _ g
  exact ⟨_,g,by omega⟩

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem universal :
    (∃c,Report Penta.Fixed.source (seed (Penta.Fixed.input q s)) c) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (correct Penta.Fixed.source (Penta.Fixed.input q s)).trans (Penta.Fixed.correct q s)

end Rule30.TrackChime.Frost.Flight.Online
