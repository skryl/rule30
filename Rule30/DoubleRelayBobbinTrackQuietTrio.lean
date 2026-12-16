import Rule30.DoubleRelayBobbinTrackQuietTrioPhysical

/-! For every nonempty Track payload, three physical lows suffice
at command numbers 2 modulo 4. No special route to exhaustion or
initial-state restriction on the Track input is needed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Trio
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

private theorem size {d : Nat} {u : Word} (g : Spaced d u) : 6≤d+u.length := by
  induction u generalizing d with
  | nil => exact g
  | cons x u ih =>
    rw [List.length_cons]
    cases x
    · have := ih (d:=d+1) g
      omega
    have := g.1
    omega

theorem short_zero {d : Nat} {u : Word} (g : Spaced d u) (l : u.length≤6) : number u=0 := by
  induction u generalizing d with
  | nil => rfl
  | cons x u ih =>
    rw [List.length_cons] at l
    cases x
    · rw [number,ih (d:=d+1) g (by omega)]
      rfl
    have := size g.2
    omega

def alarm (P w : Word) (k a b c : Nat) :=
  Test (Shape.table P) (Weave.input w).length (board (Weave.input w)) k a b c

variable {P w : Word}

theorem alarm_iff (hP : P≠[]) (w : Word) (k a b c : Nat) :
    alarm P w k a b c ↔ 2^10 ∣ number (line (Shape.table P) (Weave.input w) k) := by
  obtain ⟨d,g⟩ := spacing hP w k
  exact (linked _ _ _ _ _ _).trans (detect g k)

theorem threshold (hP : P≠[]) (w : Word) {k : Nat} (l : k%4=2) (a b c : Nat) :
    alarm P w k a b c ↔ CTS.halted (iterateSource CTS.next (boundary P w) (k+6)) := by
  rw [alarm_iff hP]
  refine ⟨Tight.six hP w k l,fun h => ?_⟩
  rw [Code.plus] at h
  have e := Nat.le_of_not_gt (fun g => Timing.before_generation
    (iterateSource CTS.next (boundary P w) k) (t:=6) g h)
  obtain ⟨d,t⟩ := spacing hP w k
  rw [short_zero t e]
  exact Nat.dvd_zero _

theorem onset (hP : P≠[]) {K k : Nat} (h : Ends (boundary P w) K) (l : k%4=2)
    (a b c : Nat) : alarm P w k a b c ↔ K-6≤k := by
  rw [threshold hP w l,h]
  omega

theorem stays (hP : P≠[]) {k a b c : Nat} (l : k%4=2)
    (h : alarm P w k a b c) {j : Nat} (t : k≤j) (a' b' c' : Nat) :
    alarm P w j a' b' c' := by
  rw [alarm_iff hP] at h ⊢
  obtain ⟨d,g,r⟩ := Tight.legal hP w k
  have z : number (line (Shape.table P) (Weave.input w) k)=0 := by
    by_cases e : line (Shape.table P) (Weave.input w) k=[]
    · rw [e];rfl
    have := r e
    exact (Tight.forced g (by omega) h).2
  suffices a : number (line (Shape.table P) (Weave.input w) j)=0 by rw [a];exact Nat.dvd_zero _
  suffices hl : ∀ n, number (line (Shape.table P) (Weave.input w) (k+n))=0 by
    rw [←Nat.add_sub_of_le t]
    exact hl _
  intro n
  induction n with
  | zero => exact z
  | succ n ih =>
    rw [Nat.add_succ,HiddenTile.Ivy.Fifo.tick]
    cases e : line (Shape.table P) (Weave.input w) (k+n) with
    | nil => rfl
    | cons x u =>
      rw [e,number] at ih
      cases x
      · change number u=0
        omega
      rw [Bool.toNat_true] at ih
      omega

def Reports (p : CTS.Program) (m : Nat) (x : Row) (n : Nat)
    (a b c : Nat → Nat) :=
  ∃j,n≤j ∧ Test p m x (4*j+2) (a j) (b j) (c j)

theorem reports (hP : P≠[]) (w : Word) (n : Nat) (a b c : Nat → Nat) :
    Reports (Shape.table P) (Weave.input w).length (board (Weave.input w)) n a b c ↔
      Weave.Stops (machine P).compile (false,w) := by
  constructor
  · rintro ⟨j,_,h⟩
    exact ⟨_,(threshold hP w (k:=4*j+2) (by omega) (a j) (b j) (c j)).mp h⟩
  rintro ⟨t,e⟩
  refine ⟨n+t,by omega,(threshold hP w (k:=4*(n+t)+2) (by omega) _ _ _).mpr ?_⟩
  rw [show 4*(n+t)+2+6=t+(4*n+3*t+8) by omega,Code.plus]
  exact Timing.sticky e _

theorem script {m : Nat} (p : Script.Table m) (s : Script.State m)
    (n : Nat) (a b c : Nat → Nat) :
    Reports Script.source (Script.input p s).length (board (Script.input p s)) n a b c ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (reports (List.length_pos_iff.mp (Script.alphabet.program_pos Script.machine))
    (Script.word p s) n a b c).trans (Script.fixed p s)

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Trio
