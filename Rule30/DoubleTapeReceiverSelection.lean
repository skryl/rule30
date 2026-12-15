import Rule30.DoubleTapeReceiverMux

/-! A physical branch selection routed through arbitrary idle time.
One finite input edit changes which data cell reaches every receiver.
The negative branch remains silent forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver
open Queue.Flare
set_option Elab.async false

def due (m : Nat) := 1+26*m

variable {x : Row} {d m : Nat} {a b c : Bool}

theorem Mux.idle (s : Mux x (d+11*m) a b c) (off : select a b c=false) (k : Nat) :
    raw x d k=false :=
  s.ready.1.waits (k:=k+1) (fun i _ => s.low off i) k (by omega)

theorem Mux.arrive (s : Mux x (d+11*m) a b c) (on : select a b c=true) :
    Onset x d (due m) ∧ Guard (run x (11*due m)) d :=
  s.ready.1.forward (s.onset on).1 (s.onset on).2

theorem Mux.route (s : Mux x (d+11*m) a b c) :
    Open x d ∧ Before x d (due m) ∧ raw x d (due m)=select a b c := by
  refine ⟨s.ready.1.lower,?_⟩
  cases v : select a b c with
  | false => exact ⟨fun i _ => s.idle v i,s.idle v _⟩
  | true => exact (s.arrive v).1

theorem Mux.detector (s : Mux x (d+11*m) a b c) :
    (select a b c=true → first x (11*due m+delay d)) ∧
    (select a b c=false → ¬Receiver.detector.eventually x) := by
  constructor
  · intro h
    obtain ⟨e,g⟩ := s.arrive h
    exact s.route.1.report e g
  exact fun h => s.route.1.silent (s.idle h)

theorem Mux.eventually (s : Mux x (d+11*m) a b c) :
    Receiver.detector.eventually x ↔ select a b c=true := by
  constructor
  · intro e
    cases h : select a b c with
    | false => exact (s.detector.2 h e).elim
    | true => rfl
  exact fun h => ⟨_,(Receiver.detector.read _).mpr (s.detector.1 h).1⟩

theorem install.switch (u : Row) (d m : Nat) (a b c : Bool) :
    let y := install u (d+11*m) a b c
    let z := install u (d+11*m) a (!b) c
    let j := port (d+11*m)
    y (j+6)=b ∧ z (j+6)=(!b) ∧ (∀ i≠j+6, z i=y i) ∧
    raw y d (due m)=select a b c ∧ raw z d (due m)=select a (!b) c ∧
    (detector.eventually y ↔ select a b c=true) ∧
    (detector.eventually z ↔ select a (!b) c=true) := by
  have p := install.ready u (d+11*m) a b c
  have q := install.ready u (d+11*m) a (!b) c
  exact ⟨p.input.2.1,q.input.2.1,install.flip _ _ _ _ _,p.route.2.2,q.route.2.2,
    p.eventually,q.eventually⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver
