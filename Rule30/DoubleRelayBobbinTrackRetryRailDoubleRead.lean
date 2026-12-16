import Rule30.DoubleRelayBobbinTrackRetryRailDoubleRun

/-! Physical locality and post-write intervention for the two-read
version. Each pair can be selected before making either observation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Double
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
set_option Elab.async false

variable {p : CTS.Program} {s : Plan}
local notation "Q" => Queue.panel p
local notation "D" => Queue.Diagonal.date p

theorem step_same {C E : Column} (a : Valid p s) {n : Nat} (z : Sparse.State)
    (h : ∀t,t<endAt p n → C t=E t) : measure p s C n z=measure p s E n z := by
  obtain ⟨_,v,y⟩ := bounds p s a n z
  rw [measure,measure,h _ (Nat.lt_trans v y),h _ y]

theorem causal {C E : Column} (a : Valid p s) {n : Nat}
    (h : ∀t,t<endAt p n → C t=E t) :
    reg p s C (n+1)=reg p s E (n+1) ∧ answer p s C n=answer p s E n := by
  have eq : reg p s C n=reg p s E n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have g : ∀t,t<endAt p n → C t=E t :=
        fun t l => h t (Nat.lt_trans l (end_order p n).2)
      rw [reg,reg,ih g]
      simp only [step_same a _ g]
  rw [reg,reg,answer,answer,eq]
  simp only [step_same a _ h,and_self]

variable (w : Word) {n : Nat}
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => record p X
local notation "N" => elapsed p w n

theorem same (a : Valid p s) (c : Channel) :
    reg p s (changed p w n c) n=reg p s F n := by
  cases n with
  | zero => rfl
  | succ n =>
    refine (causal a (fun t h => prior p w _ c t ?_)).1
    have u := disjoint p n
    have v : 3*(n+1)+1≤index (3*(n+1)) c := by cases c <;> simp [index]
    rcases Nat.eq_or_lt_of_le v with l|l
    · rw [l] at u;omega
    have k := increasing p (Queue.Diagonal.rising p l)
    omega

theorem decision (a : Valid p s) (h : w.length<n) (c : Channel) :
    answer p s (changed p w n c) n=sense p (changed p w n c) (3*n) N (s n) := by
  rw [answer,same w a,after_input w a h]
  rfl

theorem actual_start (a : Valid p s) (h : w.length≤n) (c : Channel) (used : c=.head ∨
    (c=.late ∧ F (time p s n (reg p s F n) .head)=true)) :
    start p n c (reg p s F n)=N := by
  have k := ready w a n
  cases e : reg p s F n with
  | after z =>
    rw [e] at k
    exact congrArg Reader.Cursor.nominal (show z=Sparse.actual p w n from k.1)
  | before f =>
    rw [e] at k used
    have m : Sparse.specialize p n f=Sparse.actual p w n := by
      rw [show Sparse.specialize p n=Sparse.specialize p w.length by
        rw [Nat.le_antisymm k.1.1.1 h]]
      exact k.1.1.2.1
    rcases used with rfl|⟨rfl,r⟩
    · rw [shift_head p n f k.2,m];rfl
    have d : f.extension%4=0 := by
      apply Classical.byContradiction
      intro no
      have y := tentative w a k.1
      rw [List.drop_eq_nil_of_le h,List.head?_nil] at y
      have z : F (time p s n (.before f) .head)=false := odd_late k.2 no y
      rw [z] at r
      exact Bool.false_ne_true r
    rw [shift_late p n f d,m];rfl

theorem at_start (a : Valid p s) (h : w.length≤n) (c : Channel)
    (z' : start p n c (reg p s F n)=N) :
    let T := time p s n (reg p s F n) c
    let t := Sparse.emission p w n c
    let i := Sparse.site p w n c
    t<T ∧ site p T=i+↑(T-t:Nat) ∧ F T=run X t i ∧ changed p w n c T=(!F T) := by
  rw [time,z']
  intro T t i
  have z := calendar p (a n c) t
  have b : 3*n+1≤index (3*n) c := by cases c <;> simp [index]
  have l : t<T := by
    apply Nat.lt_of_lt_of_le _ z.1
    have u := late p h c
    rcases Nat.eq_or_lt_of_le b with r|r
    · rwa [r] at u
    exact Nat.lt_trans u (increasing p (Queue.Diagonal.rising p r))
  refine ⟨l,?_,?_,flips p w n c h T z.1 z.2.1⟩
  · have m : site p T=(Q).tap (index (3*n) c)+↑T := z.2.2
    change site p T=(Q).tap (index (3*n) c)+↑t+↑(T-t:Nat)
    omega
  exact (physical p w (a n) (arrival p w n) c).trans (Sparse.generated p w n c).symm

theorem received (a : Valid p s) (h : w.length≤n) (c : Channel) (used : c=.head ∨
    (c=.late ∧ F (time p s n (reg p s F n) .head)=true)) :
    let T := time p s n (reg p s F n) c
    let t := Sparse.emission p w n c
    let i := Sparse.site p w n c
    t<T ∧ site p T=i+↑(T-t:Nat) ∧ F T=run X t i ∧ changed p w n c T=(!F T) :=
  at_start w a h c (actual_start w a h c used)

theorem documented (a : Valid p s) (h : w.length<n) (c : Channel) :
    let T := time p s n (reg p s F n) c
    let t := Sparse.emission p w n c
    let i := Sparse.site p w n c
    t<T ∧ site p T=i+↑(T-t:Nat) ∧ F T=run X t i ∧ changed p w n c T=(!F T) := by
  apply at_start w a (Nat.le_of_lt h) c
  rw [after_input w a h]
  rfl

theorem high (a : Valid p s) (h : w.length<n) :
    answer p s (changed p w n .head) n=some true ↔ (tape p w n).head?≠some true := by
  rw [decision w a h,sense]
  have v : trial p (changed p w n .head) (3*n) N (s n) .head=
      (!trial p F (3*n) N (s n) .head) :=
    every_copy p w n .head (Nat.le_of_lt h) (a n .head) _
  rw [v,physical p w (a n) (arrival p w n)]
  cases (tape p w n).head? with
  | none => simp [name]
  | some b => cases b <;> simp [name]

theorem low (a : Valid p s) (h : w.length<n) :
    answer p s (changed p w n .late) n=Sparse.swap (tape p w n).head? := by
  have v : trial p (changed p w n .late) (3*n) N (s n) .late=
      (!trial p F (3*n) N (s n) .late) :=
    every_copy p w n .late (Nat.le_of_lt h) (a n .late) _
  have u : trial p (changed p w n .late) (3*n) N (s n) .head=
      trial p F (3*n) N (s n) .head := by
    apply prior
    have x := (calendar p (a n .head) (N+(Q).P*due (3*n) .head)).2.1
    have l : D (3*n+1)<D (3*n+2) := Queue.Diagonal.rising p (by omega)
    simp only [index] at x ⊢
    by_cases e : D (3*n+1)+1=D (3*n+2)
    · rwa [e] at x
    exact Nat.lt_trans x (increasing p (by omega))
  rw [decision w a h,sense,u,v,physical p w (a n) (arrival p w n),
    physical p w (a n) (arrival p w n)]
  cases (tape p w n).head? with
  | none => rfl
  | some b => cases b <;> rfl

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Double
