import Rule30.TrackLyricWestRapidStep

/-! The cubic calendar follows the genuine trajectory. The survey
discards the original heads to find the length from physical pairs.
The first production then starts live execution. -/
namespace Rule30.TrackLyric.West.Rapid
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Slots (increment reopen)
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 1300

def running (p : CTS.Program) (w : Word) (k : Nat) :=
  ∃t,opening p w k t ∧ Empty.expanded p w k ∧ k≤t/period p ∧
    start p (trace p w) (t/period p) true

def reports (p : CTS.Program) (x : Row) := ∃t,rings p (signal p x) t

variable {p : CTS.Program} {w v : Word} {q k t : Nat} {a : Bool}

theorem survey (h : q+(Queue.body w+1)=scale k v)
    (r : start p (trace p w) q false) :
    ∃n,n+(Queue.body w+1)=scale (k+v.length) [] ∧ start p (trace p w) n false := by
  induction v generalizing q k with
  | nil => exact ⟨q,h,r⟩
  | cons a v ih =>
    let n := q+Queue.skip (3*k) a
    have next : n+(Queue.body w+1)=scale (k+1) v := by
      rw [show n=q+Queue.skip (3*k) a by rfl,Nat.add_right_comm,h,←launch,←launch,
        Queue.pop,Nat.mul_succ]
    have choice : increment p q false a=n := by rw [increment,Digits.decoded h];rfl
    have l : q<n := Nat.lt_add_of_pos_right (Queue.positive _ _)
    have y := cross h r choice l
    rw [List.length_cons,show k+(v.length+1)=k+1+v.length by omega]
    exact ih next y

theorem learned (p : CTS.Program) (w : Word) :
    ∃n,n+(Queue.body w+1)=scale w.length [] ∧ start p (trace p w) n false := by
  have r : start p (trace p w) 0 false := beginAt p _
  have h : 0+(Queue.body w+1)=scale 0 w := by simp [scale]
  have y := survey h r
  rw [Nat.zero_add] at y
  exact y

theorem kickoff (p : CTS.Program) (v : Word)
    (g : 0<(Queue.production p 0 true).length) : running p (true::v) 1 := by
  let w := true::v
  let m := Queue.body (Queue.production p 0 true)
  let s := 1+8^w.length*m
  have c : Queue.cost p (3*0) true v=s := by
    simp only [Clock.cost,Clock.waitTime,Bool.not_true,Bool.false_eq_true,if_false,
      Nat.pow_zero,Nat.zero_add]
    rfl
  have a : opening p w 0 0 := .start
  have b := Clock.advance a (v:=v) (a:=true) rfl
  simp only [c,Nat.zero_add] at b
  have e : Empty.expanded p w 1 := by
    have h : 0<(HiddenTile.Ivy.Fifo.table p 0).length := g
    have x := (Empty.charged (w:=w) (u:=v) (k:=0) rfl h).2
    have z : Empty.tailAt p w 0=w.length := Nat.zero_add _
    rw [Empty.writing,z] at x
    exact x
  refine ⟨_,b,e,?_,?_⟩
  · rw [Nat.mul_div_cancel_left _ (positive p)];exact Nat.le_add_right _ _
  obtain ⟨n,h,r⟩ := learned p w
  rw [Nat.mul_div_cancel_left _ (positive p)]
  have choice : reopen p n=s := by rw [reopen,Digits.decoded h]
  have t : 0<m := by
    unfold m
    cases u : Queue.production p 0 true with
    | nil => rw [u] at g;contradiction
    | cons d z => rw [Queue.body];omega
  have l : n<s := by
    rw [scale,Queue.body,Nat.mul_one] at h
    have := Nat.le_mul_of_pos_right (8^w.length) t
    unfold s
    omega
  exact activate h r choice l

theorem step (r : running p w k) (z : w≠[]) (e : line p w k=a::v) :
    running p w (k+1) := by
  obtain ⟨t,o,g,i,b⟩ := r
  have u := Clock.advance o e
  have l : t/period p<(t+period p*Queue.cost p (3*k) a v)/period p := by
    rw [Nat.add_mul_div_left _ _ (positive p)]
    exact Nat.lt_add_of_pos_right (Queue.crossed ..).1
  exact ⟨_,u,Nat.lt_of_lt_of_le g (lengthNext ..),Nat.lt_of_le_of_lt i l,
    cross (by rw [←e];exact (measured o).2) b (Slots.duration o g z e) l⟩

def success (p : CTS.Program) (w : Word) :=
  ∃k t i,opening p w k t ∧ line p w k=[] ∧ i<Slots.span p (t/period p) ∧
    let d := date p (t/period p) i 5
    trace p w d=true ∧ rings p (trace p w) d ∧ ∀s,rings p (trace p w) s → s=d

theorem finish (r : running p w (k+1)) (b : line p w (k+1)=[]) : success p w := by
  obtain ⟨t,o,_,l,a⟩ := r
  have h := (measured o).2
  rw [b] at h
  obtain ⟨i,g,d⟩ := done h (by omega) a
  exact ⟨_,_,i,o,b,g,d⟩

theorem progress (z : w≠[]) (x : running p w 1) (k : Nat) :
    success p w ∨ running p w (k+1) := by
  induction k with
  | zero => exact .inr x
  | succ k ih =>
    rcases ih with b|r
    · exact .inl b
    cases e : line p w (k+1) with
    | nil => exact .inl (finish r e)
    | cons b u => exact .inr (step r z e)

theorem required (z : w≠[]) (x : running p w 1)
    (d : reports p ((Queue.code p).row w)) : success p w := by
  obtain ⟨t,r⟩ := d
  rcases progress z x t with a | ⟨s,_,_,i,b⟩
  · exact a
  have := past b r
  omega

theorem reached (z : w≠[]) (x : running p w 1)
    (d : Halts CTS.next CTS.halted (CTS.initial p w)) : success p w := by
  obtain ⟨k,b⟩ := d
  rcases progress z x k with a|r
  · exact a
  exact finish r (Classical.byContradiction fun y =>
    Nat.not_lt_of_le (Nat.le_succ k) (Empty.beforeEnd y b))

theorem all (p : CTS.Program) (v : Word)
    (g : 0<(Queue.production p 0 true).length) :
    reports p ((Queue.code p).row (true::v)) ↔
      Halts CTS.next CTS.halted (CTS.initial p (true::v)) := by
  have x := kickoff p v g
  constructor
  · intro h
    obtain ⟨k,_,_,_,b,_⟩ := required (by simp) x h
    exact ⟨k,b⟩
  intro h
  obtain ⟨_,_,_,_,_,_,_,e,_⟩ := reached (by simp) x h
  exact ⟨_,e⟩

end Rule30.TrackLyric.West.Rapid
