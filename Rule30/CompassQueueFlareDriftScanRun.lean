import Rule30.CompassQueueFlareDriftScanCode

/-! No interventions. On this promised family the oscillator breaks on exactly the first empty command. At contact 2m+2 all original symbols have been consumed. The return of 001 is visible on that same run. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

variable {m i j : Nat}

def source (w : Word) (j : Nat) := iterateSource CTS.next (CTS.initial Duet.table w) j
def allowed (w : Word) := (∃ m,w=pairs (m+1)) ∨ ∃ m i,i≤m ∧ w=data m i

theorem written (l : i≤m) (h : j≤span m i) : source (data m i) j=state m (span m i-j) := by
  induction j with
  | zero => exact (initial _ _).symm
  | succ j ih =>
    have r := state_step m (span m i-(j+1)) (by unfold span last;omega)
    rw [show span m i-(j+1)+1=span m i-j by omega] at r
    rw [source,Duet.advance,←source,ih (by omega),r.2]

theorem living (m j : Nat) : source (pairs (m+1)) j=steady m j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [source,Duet.advance,←source,ih,(steady_step m j).2]

theorem read_marked (l : i≤m) (h : j≤span m i) :
    readAt m (code.row (data m i)) j=source (data m i) j := by
  rw [loaded l,positive l h,written l h]

theorem read_live (m j : Nat) :
    readAt m (code.row (pairs (m+1))) j=source (pairs (m+1)) j := by
  rw [full,negative,living]

theorem exactly (l : i≤m) :
    let w := data m i
    let x := code.row w
    let k := span m i
    First (fun j => CTS.halted (source w j)) k ∧
    First (fun j => CTS.halted (readAt m x j)) k ∧
    Hit (trace x 2) (tickAt m k) ∧
    First (double (trace x 2)) (tickAt m k) ∧
    ∀ j<k,tickAt m (j+1)=tickAt m j+wait (run x (tickAt m j) 2) := by
  dsimp only
  have v : First (fun j => CTS.halted (source (data m i) j)) (span m i) := by
    constructor
    · dsimp only;rw [written l (Nat.le_refl _),Nat.sub_self]
      exact terminal _
    intro j h
    dsimp only;rw [written l (by omega : j≤span m i),show span m i-j=span m i-(j+1)+1 by omega]
    exact (state_step m _ (by unfold last span;omega)).1
  refine ⟨v,⟨?_,?_⟩,?_⟩
  · dsimp only;rw [read_marked l (Nat.le_refl _)];exact v.1
  · intro j h
    dsimp only;rw [read_marked l (by omega : j≤span m i)]
    exact v.2 _ h
  rw [loaded l,exhaust]
  exact ⟨signal _,(signal _).first,fun _ h => synchronized _ h⟩

theorem forever (m : Nat) :
    let w := pairs (m+1)
    let x := code.row w
    Quiet (trace x 2) ∧ ∀j,¬CTS.halted (source w j) ∧ ¬CTS.halted (readAt m x j) ∧
      tickAt m (j+1)=tickAt m j+wait (run x (tickAt m j) 2) := by
  dsimp only
  rw [full]
  refine ⟨Mill.Socket.neutral,fun j => ?_⟩
  rw [living,negative]
  exact ⟨(steady_step _ _).1,(steady_step _ _).1,beats ..⟩

theorem intrinsic {w : Word} (a : allowed w) :
    (∃ t,double (trace (code.row w) 2) t) ↔ Halts CTS.next CTS.halted (CTS.initial Duet.table w) := by
  rcases a with ⟨m,rfl⟩|⟨m,i,l,rfl⟩
  · exact iff_of_false (fun ⟨t,e⟩ => (forever m).1.absent _ e)
      (fun ⟨j,h⟩ => ((forever m).2 j).1 h)
  exact iff_of_true ⟨_,(exactly l).2.2.2.1.1⟩ ⟨_,(exactly l).1.1⟩

def front (m i : Nat) := 2*m+2+2*i

theorem generated (l : i≤m) :
    let x := code.row (data m i)
    let j := front m i
    readAt m x (2*m+2)=low (pairs i ++ ([false,false,true] ++ pairs (m-i))) ∧
    readAt m x j=low ([false,false,true] ++ pairs m) ∧
    readAt m x (j+1)=high ([false,true] ++ pairs m) ∧
    readAt m bare (j+1)=high (true::pairs m) := by
  dsimp only
  rw [loaded l]
  have a : span m i-(2*m+2)=3*m+4+2*i := by unfold span;omega
  have b : span m i-front m i=3*m+4 := by unfold span front;omega
  have c : span m i-(front m i+1)=3*m+3 := by unfold span front;omega
  rw [positive l (by unfold span;omega : 2*m+2≤span m i),a,state_turn (by omega) (by omega),
    Nat.add_sub_cancel_left,turn_even,positive l (by omega : front m i≤span m i),b,
    state_turn (by omega) (by omega),Nat.sub_self,positive l (by omega : front m i+1≤span m i),c,
    negative,steady,if_neg (by unfold front;omega),state,if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_pos rfl]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan
