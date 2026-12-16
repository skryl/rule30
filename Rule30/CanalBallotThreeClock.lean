import Rule30.CanalBallotThreePath

/-! Both ordinary phases of the arriving wave supply the local
interface after a common arbitrary flight. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Three

open Meter.Thirteen
open Poll (post)
set_option Elab.async false

def start (n : Nat) := Train.lead n+63
def inlet (n : Nat) (a b : Bool) := run (Train.source n a b) (start n)
def movie (n : Nat) (a b u v w : Bool) (t : Nat) :=
  if t<start n then run (Train.source n a b) t
  else path (inlet n a b) u v w (t-start n)

variable {a b u v w : Bool} {t i n : Nat}

theorem supplied (l : 0<n) (a b : Bool) : One (inlet n a b) (!a && b) := by
  cases e : !a && b with
  | true =>
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at e
    rw [e.1,e.2,inlet,start,run_add]
    exact (Train.windows l).1
  | false =>
    have r := (Train.natural e n (start n)).phase (u:=74)
      (by unfold start Train.lead;omega)
    have same (j : Int) (p : j≤150) : inlet n a b j=Poll.sea 0 74 j := by
      obtain ⟨z,rfl⟩ : ∃z : Nat,j=post n-↑z := ⟨(post n-j).toNat,by unfold post;omega⟩
      rw [inlet,r,←Poll.align n,Poll.seaLower]
    have eq : ∀i : Fin 150,(first false).testBit i.val=Poll.sea 0 74 (0+1+↑i.val) :=
      by decide +kernel
    refine ⟨fun i => ?_,fun i g => ?_⟩
    · rw [same _ (by omega),Poll.seaLower]
    have k : i<150 := g
    rw [same _ (by omega)];exact eq ⟨i,k⟩

theorem inside (n : Nat) (a b u v w : Bool) (i : Nat) :
    movie n a b u v w (start n+i)=path (inlet n a b) u v w i := by
  rw [movie,if_neg (by omega),Nat.add_sub_cancel_left]

theorem ordinary (n : Nat) (a b : Bool) :
    movie n a b false false false=run (Train.source n a b) := by
  funext t
  by_cases l : t<start n
  · rw [movie,if_pos l]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [inside,genuine,inlet,run_add]

theorem follow (n : Nat) (a b u v w : Bool) (t : Nat) (j : Int) (l : j≤0) :
    movie n a b u v w (t+1) j=Rule30.step (movie n a b u v w t) j := by
  by_cases q : t+1<start n
  · rw [movie,if_pos q,movie,if_pos (by omega),run]
  by_cases e : t+1=start n
  · rw [movie,if_neg (by omega),show t+1-start n=0 by omega,movie,if_pos (by omega)]
    change Gate.switch (inlet n a b) 50 u j=run (Train.source n a b) (t+1) j
    rw [Gate.switch,decide_eq_false (by omega),Bool.false_and,Bool.xor_false,e,inlet]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show start n≤t by omega)
  rw [Nat.add_assoc,inside,inside,follows _ _ _ _ _ _ l]

theorem onClock (l : ∀i<t,¬hit (movie n a b u v w i) 0) :
    Lower (movie n a b u v w t) 0 (11+t) := by
  induction t with
  | zero =>
    intro j
    rw [movie,if_pos (by unfold start;omega),run,Train.source,Gate.board,
      if_neg (by unfold post;omega),if_neg (by unfold post;omega),Poll.align,Poll.seaLower]
  | succ t ih =>
    have h := (ih (fun i r => l _ (by omega))).next (l t (by omega))
    intro j
    rw [follow _ _ _ _ _ _ _ _ (by omega),←Nat.add_assoc]
    exact h j

theorem unmarked (e : (!a && b)=false) (n t : Nat) : ¬hit (run (Train.source n a b) t) 0 := by
  have q := Gate.quiet (post n) (a:=a) (b:=b) (u:=false) (v:=false)
    (by simp [Gate.result,e]) (13*n) t
  rw [Gate.genuine,show post n-41*↑(13*n:Nat)=0 by unfold post;omega] at q
  exact q

theorem prior (n : Nat) (a b u v w : Bool) (r : i<start n) : ¬hit (movie n a b u v w i) 0 := by
  rw [movie,if_pos r]
  cases e : !a && b with
  | false => exact unmarked e n _
  | true =>
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at e
    rw [e.1,e.2]
    exact (Train.arrives n).2 _ (by unfold start at r;omega)

theorem dark (l : 0<n) (e : answer (!a && b) u v w=false) (i : Nat) :
    ¬hit (movie n a b u v w i) 0 := by
  cases z : filled (!a && b) u v w with
  | true =>
    by_cases r : i<start n
    · exact prior _ _ _ _ _ _ r
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt r)
    rw [inside]
    exact (supplied l a b).stop e z j
  | false =>
    simp only [filled,Bool.or_eq_false_iff] at z
    rw [z.1.1.2,z.1.2,z.2,ordinary]
    exact unmarked z.1.1.1 n _

theorem bright (l : 0<n) (e : answer (!a && b) u v w=true) :
    Pulse (movie n a b u v w (start n+158)) 0 ∧
    ∀ i<start n+158,¬hit (movie n a b u v w i) 0 := by
  obtain ⟨p,q⟩ := (supplied l a b).send e
  refine ⟨by rw [inside];exact p,?_⟩
  intro i h
  by_cases r : i<start n
  · exact prior _ _ _ _ _ _ r
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt r)
  rw [inside]
  exact q _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Three
