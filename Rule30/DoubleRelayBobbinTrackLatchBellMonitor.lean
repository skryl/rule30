import Rule30.DoubleRelayBobbinTrackLatchBellReader

/-! An aligned-clock receiver sees only the four local samples.
The equivalence below covers every aligned instant, with no external
notice that the previous tick was a pulse. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Bell.Reader
open ForwardLoom.B75
set_option Elab.async false

variable {D : Nat → Nat} {x : Row} {n : Nat}

theorem before (h : Meter.Schedule D) (g : Meter.Ready x (Meter.slot 0)) :
    state (stream x (pin D)) (epoch D 0)=.start := by
  have a := rest (stream x (pin D)) 0 (epoch D 0)
    (fun _ _ b => idle g (pre h (by omega)))
  rw [Nat.zero_add] at a
  exact a

theorem after (h : Meter.Schedule D) (g : Meter.Ready x (Meter.slot 0)) (i : Nat) :
    state (stream x (pin D)) (epoch D (i+1))=
    next (state (stream x (pin D)) (epoch D i)) (stream x (pin D) (epoch D i)) := by
  let m := epoch D (i+1)-(epoch D i+1)
  have b := later h (i:=i)
  have a : epoch D i+1+m=epoch D (i+1) := by unfold m;omega
  have e := rest (stream x (pin D)) (epoch D i+1) m
    (fun _ l t => idle g (vacant h l (by omega)))
  rw [a,state] at e
  exact e

theorem second (h : Meter.Schedule D) (g : Meter.Ready x (Meter.slot 0)) :
    state (stream x (pin D)) (epoch D 1)=.sync := by
  rw [after h g 0,before h g,next,if_neg (priming h g)]

theorem track (h : Meter.Schedule D) (g : Meter.Ready x (Meter.slot 0))
    (a : adjust (digit D) 0=1) (i : Nat) :
    state (stream x (pin D)) (epoch D (i+2))=
    .track (rate (digit D 0)) (progress (adjust (digit D)) (i+1)) := by
  have e (i : Nat) : digit D i<7 := Nat.mod_lt _ (by decide)
  induction i with
  | zero =>
    rw [after h g 1,second h g,information h g 0,next,if_neg (Nat.ne_of_lt (e 0)),progress,a]
    rfl
  | succ i ih =>
    rw [after h g (i+2),ih,information h g (i+1),next,if_neg (Nat.ne_of_lt (e (i+1)))]
    change State.track _ (extend _ (scale _ _))=_
    rw [normalized _ (e 0) a] <;> rfl

theorem current (h : Meter.Schedule D) (g : Meter.Ready x (Meter.slot 0))
    (a : adjust (digit D) 0=1) (i : Nat) :
    alarm (stream x (pin D)) (epoch D (i+1))=true ↔
      ∃k,i=k+3 ∧ pattern (adjust (digit D)) k := by
  rw [←complete,alarm,information h g]
  cases i with
  | zero => rw [second h g];simp [rings,progress]
  | succ i =>
    have e (k : Nat) : digit D k<7 := Nat.mod_lt _ (by decide)
    rw [track h g a i,rings,decide_eq_true_eq,normalized _ (e 0) a,
      and_iff_right (Nat.ne_of_lt (e (i+1)))]

theorem verdict (h : Meter.Schedule D) (g : Meter.Ready x (Meter.slot 0))
    (a : adjust (digit D) 0=1) (n : Nat) :
    alarm (stream x (pin D)) n=true ↔
      ∃k,n=epoch D (k+4) ∧ pattern (adjust (digit D)) k := by
  constructor
  · intro b
    have p : pin D n=true := by
      cases y : pin D n
      · rw [alarm,idle g y,(silent _).2] at b
        contradiction
      · rfl
    obtain ⟨i,rfl⟩ := (contact h _).mp p
    cases i with
    | zero => rw [alarm,before h g] at b;exact (Bool.false_ne_true b).elim
    | succ i =>
      obtain ⟨k,rfl,z⟩ := (current h g a i).mp b
      exact ⟨k,rfl,z⟩
  rintro ⟨k,rfl,z⟩
  exact (current h g a (k+3)).mpr ⟨k,rfl,z⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Bell.Reader

namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
open ForwardLoom.B75
set_option Elab.async false

variable {x : Row} {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def channel := pin (pulses Script.P (Script.word p s))

theorem monitor (g : Meter.Ready x (Meter.slot 0)) (j : Nat) :
    Reader.alarm (stream x (channel p s)) j=true ↔
      ∃k,j=epoch (pulses Script.P (Script.word p s)) (k+4) ∧ pattern (station p s x) k := by
  have h := Script.correct p s
  have a : station p s x 0=1 := by
    rw [truth p s g]
    exact first_gap tuned h (lead _ _ _) (reading h).1 (reading h).2 false
  have u := supplied p s
  have z := funext (meter u g)
  unfold station at a ⊢
  rw [z] at a ⊢
  exact Reader.verdict u g a j

theorem finite (g : Meter.Ready x (Meter.slot 0)) (b : Nat) :
    (∃j,b≤j ∧ Reader.alarm (stream x (channel p s)) j=true) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨j,_,w⟩
    obtain ⟨k,_,a⟩ := (monitor p s g j).mp w
    exact (result p s g 0).mp ⟨k,Nat.zero_le _,a⟩
  intro y
  obtain ⟨k,l,a⟩ := (result p s g b).mpr y
  have u := rank (supplied p s) (k+4)
  exact ⟨_,Nat.le_trans (Nat.le_trans l (Nat.le_add_right _ 4)) u,
    (monitor p s g _).mpr ⟨k,rfl,a⟩⟩

theorem fixed :
    ∃a : Encoding,∀{m : Nat} (q : Fin m → Two.Instr (Fin m)) (v : Two.Config (Fin m)) (b : Nat),
      (∃j,b≤j ∧ Reader.alarm (stream (a.row []) (channel q v)) j=true) ↔
        Halts (Two.step q) (Two.stopped q) v := by
  obtain ⟨a,y⟩ := Meter.stationary
  exact ⟨a,fun q v b => finite q v y b⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
