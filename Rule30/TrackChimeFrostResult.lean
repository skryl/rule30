import Rule30.TrackChimeFrostPair

/-! The arrival at site zero now has a time independent of rank
positions. All contacts are gated by raw ones, and the station that
receives the alarm is still an auxiliary component. -/
namespace Rule30.TrackChime.Frost
open HiddenTile.Ivy.Fifo (Word line)
open Divider (origin Wire)
set_option Elab.async false
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word) [layout : Layout p w]

theorem required (t : Nat) (h : listen p w t=true) :
    ∃n j,t=2*n ∧ j+15≤t ∧ bit p w j n=true ∧ ∀k,k<j → bit p w k n=false := by
  have z : t%2=0 := of_decide_eq_true (((Bool.and_eq_true _ _).mp h).1)
  obtain ⟨n,g⟩ : ∃n,t=2*n := ⟨t/2,by omega⟩
  rw [g,arrived] at h
  obtain ⟨j,b⟩ := h
  obtain ⟨r,a,y,e,l⟩ := (fired _ _ _ _).mp (actual _ _ _ _ b)
  refine ⟨n,j,g,by rw [g];exact inTime _ _ _ _ b,((Bool.and_eq_true _ _).mp (actual _ _ _ _ b)).2,?_⟩
  intro k s
  rw [bit,window _ _ _ _ _ e l k (by omega),decide_eq_false (by omega)]

theorem prior (t : Nat) (h : listen p w t=true) :
    ∃i,line p w i=[] ∧ 2*Snap.date p w i≤t := by
  obtain ⟨n,j,rfl,v⟩ := (observed p w t).mp h
  rw [Slate.same] at v
  have g : Snap.wire p w j n=true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp v).1).1
  rcases Snap.covered p w j with ⟨i,a,l⟩|⟨i,b,_,d⟩
  · by_cases u : origin p w+j<Snap.seat p w i
    · rw [Snap.fire,(Snap.transparent a u).2] at v;contradiction
    have y : origin p w+j=Snap.seat p w i := by omega
    by_cases b : line p w i=[]
    · obtain ⟨k,e⟩ := (a.2 n).mp g
      exact ⟨_,b,by omega⟩
    rw [Snap.fire,y,(Snap.writer a b).2] at v;contradiction
  have := d n g
  exact ⟨_,b,by omega⟩

theorem receipt (i : Nat) (a : Snap.Reached p w i) (b : line p w i=[]) (k : Nat) :
    listen p w (2*(Snap.date p w i+2*k*Divider.span p w i))=true := by
  obtain ⟨j,e,h⟩ := a
  rw [observed]
  refine ⟨_,j,rfl,?_⟩
  rw [Slate.same,Snap.fire,e]
  exact Snap.terminal h b k

theorem repeated (cut : Nat) :
    (∃t,cut≤t ∧ listen p w t=true) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,_,h⟩
    obtain ⟨i,g,_⟩ := prior p w t h
    exact ⟨i,g⟩
  rintro ⟨i,g⟩
  have h : ∃k,Snap.Reached p w k ∧ line p w k=[] :=
    (Snap.reachesEnd p w i).elim (fun v => ⟨i,v,g⟩) id
  obtain ⟨k,a,b⟩ := h
  have f := receipt p w k a b cut
  obtain ⟨_,_,r⟩ := a
  have := Nat.le_mul_of_pos_right (2*cut) r.1
  exact ⟨_,by omega,f⟩

theorem result :
    (∃t,listen p w t=true) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  simpa using repeated p w 0

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem universal :
    (∃t,listen Penta.Fixed.source (Penta.Fixed.input q s) t=true) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (result Penta.Fixed.source (Penta.Fixed.input q s)).trans (Penta.Fixed.correct q s)

theorem skipped (cut : Nat) :
    (∃t,cut≤t ∧ listen Penta.Fixed.source (Penta.Fixed.input q s) t=true) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (repeated Penta.Fixed.source (Penta.Fixed.input q s) cut).trans (Penta.Fixed.correct q s)

end Rule30.TrackChime.Frost
