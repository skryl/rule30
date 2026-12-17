import Rule30.TrackFlagSliceReport

/-! A report of the raw listener requires a physical transfer.
These transfers are separated, ordered and individually exact. -/
namespace Rule30.TrackPairRead.Slice
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Glide (P pos)
open TrackFlag.Walk.Feed (date)
open TrackFlag.Slate (matchAt signal)
open TrackFlag.Slate.Registers (image)
open Solo (Stamp finish)
open Fresh (fromTick)
set_option Elab.async false
set_option maxHeartbeats 1900000

variable {p : CTS.Program} {r m u v e t j : Nat} {w : Word}

def feed (p : CTS.Program) (w : Word) (m r : Nat) := fromTick (trace p w m) r

theorem immediate (p : CTS.Program) (m e : Nat) : first p m e+6≤last p m e := by
  unfold first last finish;omega

theorem ordered (p : CTS.Program) (m : Nat) (l : 0<e) (h : e<j) :
    last p m e<shift p m j := by
  have a := Cluster.step (pos p) m l
  have b := Cluster.enough p e
  have d := Solo.room p e
  have y : shift p m (e+1)≤shift p m j := Cluster.monotone (pos p) m (Nat.succ_pos _) h
  unfold last shift at *
  omega

theorem increasing (p : CTS.Program) (m : Nat) (l : 0<e) (h : e<j) :
    last p m e<last p m j := by
  have u := ordered p m l h
  unfold last at *;omega

theorem detectable (a : Stamp p) (w : Word) (m r t : Nat) :
    Single.Reader.hit (feed p w m r) t=true ↔
      ∃e,0<e ∧ matchAt (P p) w e ∧ r+4≤first p m e ∧ r+t+3=last p m e := by
  rw [Single.Reader.atTick]
  constructor
  · rintro ⟨l,h⟩
    obtain ⟨e,d,g,s,k⟩ := needed a h
    exact ⟨e,d,g,s,by omega⟩
  rintro ⟨e,d,g,s,k⟩
  have u := immediate p m e
  exact ⟨by omega,enough a d g s (by omega)⟩

theorem wants (a : Stamp p) (w : Word) (m r t : Nat) :
    (Solo.state p (feed p w m r) t).third=true ↔
      ∃e,0<e ∧ matchAt (P p) w e ∧ r+4≤first p m e ∧ r+t=last p m e := by
  by_cases h : 3≤t
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm 3 u,Solo.delayed,detectable a,←Nat.add_assoc]
  constructor
  · intro k
    rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with d|d|d <;> subst t <;> contradiction
  rintro ⟨e,_,_,l,y⟩
  have := immediate p m e
  omega

theorem requires (a : Stamp p) (h : Solo.hit p (feed p w m r) t=true) :
    ∃e,0<e ∧ matchAt (P p) w e ∧ r+4≤first p m e ∧ r+t=last p m e := by
  apply (wants a w m r t).mp
  by_cases y : (Solo.state p (feed p w m r) t).third=true
  · exact y
  simp only [Solo.hit,Solo.transition,Solo.sample,if_neg y,Bool.false_eq_true] at h

theorem transfer (a : Stamp p) (m : Nat) (l : 0<e) (g : matchAt (P p) w e) :
    trace p w m (last p m e)=signal e := by
  have h := Solo.room p e
  have y : date p e≤finish p e := Nat.le_add_right ..
  rw [last,Nat.add_assoc,sample w m l (by omega) (by omega)]
  exact Solo.payload a.1 g.1 g.2

theorem quiet (a : Stamp p) (w : Word) (m r : Nat) (h : u≤v)
    (q : ∀e,0<e → r+u≤last p m e → last p m e<r+v → False) :
    (Solo.state p (feed p w m r) v).buffer=(Solo.state p (feed p w m r) u).buffer := by
  induction h with
  | refl => rfl
  | @step v h ih =>
    have low : u≤v := h
    have d : ¬(Solo.state p (feed p w m r) v).third=true := by
      intro k
      obtain ⟨e,l,_,_,s⟩ := (wants a w m r v).mp k
      exact q e l (by omega) (by omega)
    rw [Solo.state]
    simp only [Solo.transition,Solo.sample,if_neg d]
    exact ih (fun e l y b => q e l y (by omega))

end Rule30.TrackPairRead.Slice
