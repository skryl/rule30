import Rule30.CompassQueueFlareDriftStream

/-! After any sequence of repaired writes, one pair replacement launches the corresponding ordinary computation. Its first double zero occurs after the decoded tape empties. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

/-- Repaired writes up to lap n. Replace the pair once and leave Rule 30 alone. -/
def release (f : Nat → Bool) (n : Nat) (a b : Bool) (t : Nat) :=
  if t<lap n then stream f t else run (board n a b) (t-lap n)
def column (f : Nat → Bool) (n : Nat) (a b : Bool) (t : Nat) := release f n a b t 2

variable (f : Nat → Bool) (n : Nat) {a b : Bool} {j t : Nat}

theorem before (a b : Bool) (h : t<lap n) :
    release f n a b t=stream f t := if_pos h

theorem leading (l : 0<n) : Rule30.step (stream f (lap n-1))=bare := by
  rw [stream,if_neg (by unfold lap;omega),←run,Nat.succ_eq_add_one,Nat.sub_add_cancel (by unfold lap;omega),periodic]

theorem placed (a b : Bool) (i : Int) :
    release f n a b (lap n) i=
    (if i=598+↑(lap n) then !a else if i=597+↑(lap n) then b else bare i) := by
  rw [release,if_neg (by omega),Nat.sub_self,run,literal,rail,
    show (597:Int)+↑(lap n)+1=598+↑(lap n) by omega]

theorem continued (a b : Bool) (l : lap n≤t) :
    release f n a b (t+1)=Rule30.step (release f n a b t) := by
  rw [release,release,if_neg (by omega),if_neg (by omega),
    show t+1-lap n=t-lap n+1 by omega,run]

theorem atContact (h : active a b j) :
    let s := lap n+stamp j
    view (release f n a b s) (597+↑s)=source a b j ∧
    s+wait (release f n a b s 2)=lap n+stamp (j+1) := by
  dsimp only
  rw [release,if_neg (by omega),Nat.add_sub_cancel_left,
    show (597:Int)+↑(lap n+stamp j:Nat)=rail n+↑(stamp j) by unfold rail;omega,
    rhythm n h,←Nat.add_assoc]
  exact ⟨reads n h,rfl⟩

theorem clockTrace (a b : Bool) :
    column f n a b=splice (fun t => stream f t 2) (trace (board n a b) 2) (11*(26*n)) := by
  funext t
  rw [column,release,splice,show 11*(26*n)=lap n by unfold lap;omega]
  split <;> rfl

theorem verdict (a b : Bool) :
    (Halts CTS.next CTS.halted (Duet.start a b) → Hit (column f n a b) (due n)) ∧
    (¬Halts CTS.next CTS.halted (Duet.start a b) → Quiet (column f n a b)) := by
  rw [clockTrace,show due n=11*(26*n)+stop n by unfold due stop;omega]
  exact ⟨fun h => ((outcome n a b).1 h).later (silent f) (26*n),
    fun h => ((outcome n a b).2 h).later (silent f) (26*n)⟩

theorem iff_halts (a b : Bool) :
    (∃ t,double (column f n a b) t) ↔ Halts CTS.next CTS.halted (Duet.start a b) := by
  constructor
  · rintro ⟨t,q⟩
    exact Classical.byContradiction (fun h => ((verdict f n a b).2 h).absent t q)
  intro h
  exact ⟨_,((verdict f n a b).1 h).first.1⟩

theorem afterEmpty (q : a=true ∨ b=false) :
    let j := Duet.commands a b
    let s := lap n+stamp j
    CTS.halted (view (release f n a b s) (597+↑s)) ∧
    s<due n ∧ First (double (column f n a b)) (due n) := by
  have u := (atContact f n (show active a b (Duet.commands a b) from (Duet.stopped q).1)).1
  dsimp only
  rw [u]
  exact ⟨(Duet.stopped q).2.1,by
    have := (empty n q).2.1
    unfold stop at this
    unfold lap due
    omega,((verdict f n a b).1 ((Duet.halts _ _).mpr q)).first⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift
