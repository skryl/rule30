import Rule30.CanalBallotTrainWindow

/-! One orbit from initialization through the first stationary alarm,
including the entire lead-in before either possible intervention. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Train

open Meter.Thirteen
open Poll (post)
set_option Elab.async false

def movie (n : Nat) (a b u v : Bool) (t : Nat) :=
  if t<lead n then run (source n a b) t else body n a b u v (t-lead n)

variable {a b u v : Bool} {n t i : Nat}

theorem starts (a b u v : Bool) (r : t≤lead n) :
    movie n a b u v t=run (source n a b) t := by
  rw [movie]
  split
  · rfl
  rw [show t=lead n by omega,Nat.sub_self]
  rfl

theorem inside (n : Nat) (a b u v : Bool) (i : Nat) :
    movie n a b u v (lead n+i)=body n a b u v i := by
  rw [movie,if_neg (by omega),Nat.add_sub_cancel_left]

theorem ordinary (n : Nat) (a b : Bool) : movie n a b false false=run (source n a b) := by
  funext i
  by_cases h : i<lead n
  · exact starts _ _ _ _ (by omega)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  rw [inside,body,Gate.genuine,enter,run_add]

theorem fromHere (n : Nat) (a b u v : Bool) (i : Nat) :
    movie n a b u v (lead n+221+i)=run (movie n a b u v (lead n+221)) i := by
  rw [Nat.add_assoc,inside,inside,body,Gate.resumeAt _ _ _ _ (by decide)]

theorem follows (n : Nat) (a b u v : Bool) (i : Nat) (j : Int) (r : j≤0) :
    movie n a b u v (i+1) j=Rule30.step (movie n a b u v i) j := by
  by_cases h : i<lead n
  · rw [starts _ _ _ _ (by omega),starts _ _ _ _ (by omega),run]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  rw [Nat.add_assoc,inside,inside,body,Gate.pathStep _ _ _ _ _ _ r]

theorem onClock (l : ∀i<t,¬hit (movie n a b u v i) 0) :
    Lower (movie n a b u v t) 0 (11+t) := by
  induction t with
  | zero =>
    intro j
    rw [starts _ _ _ _ (Nat.zero_le _),run,source,Gate.board,
      if_neg (by unfold post;omega),if_neg (by unfold post;omega),Poll.align,Poll.seaLower]
  | succ t ih =>
    have h := (ih (fun i r => l _ (by omega))).next (l t (by omega))
    intro j
    rw [follows _ _ _ _ _ _ _ (by omega),←Nat.add_assoc]
    exact h j

theorem prior (n : Nat) (a b u v : Bool) (l : i<lead n) :
    ¬hit (movie n a b u v i) 0 := by
  rw [starts _ _ _ _ (by omega)]
  cases e : !a && b with
  | false =>
    have r := Gate.quiet (post n) (a:=a) (b:=b) (u:=false) (v:=false)
      (by simp [Gate.result,e]) (13*n) i
    rw [Gate.genuine,show post n-41*↑(13*n:Nat)=0 by unfold post;omega] at r
    exact r
  | true =>
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at e
    rw [e.1,e.2]
    exact (arrives n).2 _ (by omega)

theorem dark (l : 0<n) (m : SingleEdit u v) (e : Gate.result a b u v=false) (i : Nat) :
    ¬hit (movie n a b u v i) 0 := by
  by_cases h : i<lead n
  · exact prior _ _ _ _ _ h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  rw [inside]
  exact (window l a b m).veto e j

theorem bright (l : 0<n) (m : SingleEdit u v) (e : Gate.result a b u v=true) :
    Pulse (movie n a b u v (lead n+221)) 0 ∧
    ∀i<lead n+221,¬hit (movie n a b u v i) 0 := by
  obtain ⟨p,q⟩ := (window l a b m).send e
  refine ⟨by rw [inside];exact p,?_⟩
  intro i h
  by_cases r : i<lead n
  · exact prior _ _ _ _ _ r
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt r)
  rw [inside]
  exact q _ (by omega)

theorem terminal (l : 0<n) (m : SingleEdit u v) (e : Gate.result a b u v=true) :
    let y := movie n a b u v
    Cycle.one (y (Gate.Tag.offset n+20))=[false] ∧
    Cycle.Miss y (Gate.Tag.offset n+21) := by
  obtain ⟨p,q⟩ := bright l m e
  have r := fromHere n a b u v
  rw [show lead n+221=Cycle.date (Gate.Tag.entry n)+5 by
    unfold lead Cycle.date Gate.Tag.entry;omega] at p q r
  have h := Cycle.fromZero (j:=Gate.Tag.entry n) (y:=movie n a b u v)
    (fun i b => onClock (t:=i) (fun j a => q j (by omega)) 3) ⟨p.1,p.now.2⟩ r
  rw [show Cycle.date (Gate.Tag.entry n)+12=Gate.Tag.offset n+20
        by unfold Cycle.date Gate.Tag.entry Gate.Tag.offset;omega,
    show Cycle.date (Gate.Tag.entry n)+13=Gate.Tag.offset n+21
        by unfold Cycle.date Gate.Tag.entry Gate.Tag.offset;omega] at h
  exact ⟨h.2.1,h.2.2.2⟩

theorem outcome (l : 0<n) (a b : Bool) (m : SingleEdit u v) :
    ((∃t,Cycle.alarm (movie n a b u v) t) ↔ Gate.result a b u v=true) ∧
    (Gate.result a b u v=true → Cycle.Miss (movie n a b u v) (229+1677*n)) := by
  rw [show 229+1677*n=Gate.Tag.offset n+21 by unfold Gate.Tag.offset;omega]
  cases e : Gate.result a b u v with
  | false =>
    exact ⟨iff_of_false (fun ⟨t,g⟩ =>
      Cycle.dormant (fun i _ => onClock (t:=i) (fun k _ => dark l m e k) 3) g)
      (by decide),fun h => False.elim (Bool.false_ne_true h)⟩
  | true =>
    have q := (terminal l m e).2
    exact ⟨iff_of_true ⟨_,q.2.2.2.1⟩ rfl,fun _ => q⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Train
