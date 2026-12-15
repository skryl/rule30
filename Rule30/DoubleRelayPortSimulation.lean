import Rule30.DoubleRelayPortEvents

/-!
The empty detector reports actual exhaustion of the certified
queues. The relation starts at a stationary input or a pending
write. Subsequent source states are related at the pending writes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay

def Live (a : Phase) (c : CTS.Config (source a)) (x : Row) :=
  ∃ i q, c=config a i q ∧ allowed (control a i) q=true ∧ (Ready a i x q ∨ Slot a i x q)

variable {a : Phase} {i : Nat} {x : Row} {q : State} {c : CTS.Config (source a)}

theorem Live.finish (h : Live a c x) (v : CTS.halted c) : emptyAlarm.eventually x := by
  obtain ⟨i,q,rfl,_,e⟩ := h
  obtain rfl := (halted _ _ _).mp v
  rcases e with e|e
  · have z := e.write.seen
    rw [←run_add] at z
    exact ⟨663+455,z.read.mpr ((show ∀ p : Phase, action p 0=0 by decide) _)⟩
  exact ⟨455,e.seen.read.mpr rfl⟩

theorem Live.step (h : Live a c x) (v : ¬CTS.halted c) :
    ∃ k : Nat, 0<k ∧ Live a (CTS.next c) (run x k) ∧
      ∀ j<k, ¬emptyAlarm.fires (run x j) := by
  obtain ⟨i,q,rfl,w,e⟩ := h
  have ne : q≠0 := fun eq => v ((halted _ _ _).mpr eq)
  have g := (closed _ _ w).1
  rw [nextPhase] at g
  rw [ordinary _ _ _ w v]
  rcases e with e|e
  · exact ⟨663,by decide,⟨_,_,rfl,g,.inr e.write⟩,fun _ u => e.quiet u⟩
  exact ⟨6566,by decide,⟨_,_,rfl,g,.inr e.next⟩,fun _ u => e.quiet ne u⟩

def sim (a : Phase) : Simulation (@CTS.next (source a)) CTS.halted emptyAlarm where
  Rel := Live a
  finish := Live.finish
  advance := Live.step

def identify : Word → State
  | [true] => 1
  | [false,true] => 2
  | [true,false,true] => 3
  | [true,true] => 4
  | _ => 0

theorem identify_word (q : State) : identify (word q)=q := by decide +revert +kernel

def encoder (a : Phase) := Stream.compile (board a) 0 3 identify

theorem installed (a : Phase) (q : State) :
    (encoder a).row (word q)=Stream.input (board a) q := by
  rw [encoder,(fixed _).built,identify_word]

theorem budget (a : Phase) (q : State) :
    ((encoder a).data (word q)).length+(encoder a).left.bits.length≤19744+2^39396 := by
  have h := Stream.budget (board a) 0 3 identify (word q)
  dsimp only at h
  rw [period,show 2+6566*(0+3)+44=19744 by decide,show 2*(6566*(0+3))=39396 by decide] at h
  exact h

theorem start (h : allowed a q=true) :
    (sim a).Rel (CTS.initial (source a) (word q)) ((encoder a).row (word q)) := by
  rw [installed]
  have z : control a 0=a := Fin.ext (by unfold control phase;dsimp;omega)
  exact ⟨0,q,rfl,by rwa [z],.inl (Stream.start _ _)⟩

theorem correct (h : allowed a q=true) :
    Halts CTS.next CTS.halted (CTS.initial (source a) (word q)) ↔
      emptyAlarm.eventually ((encoder a).row (word q)) :=
  (sim a).correct (start h)

theorem returned (h : allowed a q=true) (n : Nat) :
    let x := (encoder a).row (word q)
    let s := state a q (n+1)
    let u := run x (6566*n+663)
    Slot a (n+1) u s ∧ Live a (config a (n+1) s) u ∧
      Pent.read (run x (6566*(n+1)))=s ∧
      (alarm s).fires (run x (6566*n+1118)) := by
  have w := written a q n
  dsimp only
  rw [installed]
  exact ⟨w,⟨_,_,rfl,valid a q h _,.inr w⟩,(ready a q _).2.readout,
    (events _ _ _ _).mpr ⟨n,rfl,rfl⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay
