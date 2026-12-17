import Rule30.PentaTollEastStrikeGridFifoCadenceAssess

/-! Self-synchronized evaluation on the untouched literal board.
The observer receives only the finite list of measured bits. No
startup marker, extra field, cutoff or input length is supplied. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Bare
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Probe (fixedBoard)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1500

def observe (cut : Nat) (w : Word) :=
  (List.range w.length).any fun a =>
    guide 2 (cut+a) && !play w a &&
    ((List.range w.length).any fun b =>
      guide 6 (cut+b) && !play w b &&
      assess cut (horizon (cut+a)+horizon (cut+b)) w)

def monitor (go : Nat → Word → Bool) (w : Word) :=
  (List.range w.length).any fun a =>
    (List.range w.length).any fun b =>
      Sync.framed w a b && go (b-2*a) w

def read := monitor observe

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem understood (cut t : Nat) (h : observe cut (segment (recording p s) cut t)=true) :
    Halts (Two.step p) (Two.stopped p) s := by
  simp only [observe,List.any_eq_true,List.mem_range,Bool.and_eq_true,
    Bool.not_eq_true',segmentLength] at h
  obtain ⟨a,l,⟨y,e⟩,b,u,⟨z,f⟩,g⟩ := h
  rw [segment,played _ _ _ l] at e
  rw [segment,played _ _ _ u] at f
  exact correct p s cut _ t (certified p s _ _ y e z f) g

theorem observed (cut : Nat) (h : Halts (Two.step p) (Two.stopped p) s) :
    ∃k,∀t,k≤t → observe cut (segment (recording p s) cut t)=true := by
  obtain ⟨a,v,y,e⟩ := diverge p s 2 (.inl rfl) cut
  obtain ⟨b,r,z,f⟩ := diverge p s 6 (.inr rfl) cut
  obtain ⟨k,g⟩ := sufficient p s cut _ (certified p s a b y e z f) h
  refine ⟨a+b+k+1,?_⟩
  intro t l
  simp only [observe,List.any_eq_true,List.mem_range,Bool.and_eq_true,
    Bool.not_eq_true',segmentLength]
  refine ⟨a-cut,by omega,⟨by rw [Nat.add_sub_of_le (by omega),y],?_⟩,
    b-cut,by omega,⟨by rw [Nat.add_sub_of_le (by omega),z],?_⟩,?_⟩
  · exact (segmentAt _ _ _ _ (by omega) (by omega)).trans e
  · exact (segmentAt _ _ _ _ (by omega) (by omega)).trans f
  rw [Nat.add_sub_of_le (show cut≤a by omega),Nat.add_sub_of_le (show cut≤b by omega)]
  exact g _ (by omega)

theorem synchronized (go : Nat → Word → Bool) (cut t : Nat)
    (h : monitor go (segment (recording p s) cut t)=true) :
    go cut (segment (recording p s) cut t)=true := by
  simp only [monitor,List.any_eq_true,Bool.and_eq_true] at h
  obtain ⟨i,_,j,_,b,e⟩ := h
  rwa [Sync.origin (installed p s) cut t i j b] at e

theorem listening (go : Nat → Word → Bool) (cut : Nat)
    (h : ∃k,∀t,k≤t → go cut (segment (recording p s) cut t)=true) :
    ∃k,∀t,k≤t → monitor go (segment (recording p s) cut t)=true := by
  obtain ⟨u,d⟩ := h
  obtain ⟨i,j,v,e⟩ := Sync.acquired (installed p s) cut
  refine ⟨u+v,?_⟩
  intro t l
  obtain ⟨a,b,f⟩ := e t (by omega)
  simp only [monitor,List.any_eq_true,Bool.and_eq_true,List.mem_range,segmentLength]
  exact ⟨i,a,j,b,f,by rw [Sync.origin (installed p s) cut t i j f];exact d t (by omega)⟩

theorem sound (cut t : Nat) (h : read (segment (recording p s) cut t)=true) :
    Halts (Two.step p) (Two.stopped p) s :=
  understood p s cut t (synchronized p s observe cut t h)

theorem persistent (cut : Nat) (h : Halts (Two.step p) (Two.stopped p) s) :
    ∃k,∀t,k≤t → read (segment (recording p s) cut t)=true :=
  listening p s observe cut (observed p s cut h)

theorem detects (cut : Nat) :
    (∃t,read (segment (recording p s) cut t)=true) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨t,b⟩
    exact sound p s cut t b
  intro h
  obtain ⟨m,g⟩ := persistent p s cut h
  exact ⟨m,g m (Nat.le_refl _)⟩

theorem combined (cut : Nat) :
    let x := (fixedBoard p s).x
    ((∃t,read (segment (fun i => run x i (Sync.site i)) cut t)=true) ↔
      Halts (Two.step p) (Two.stopped p) s) ∧
    ((∃t,cut≤t ∧ Plate.alarm.fires (run x t)) ↔
      ∃k,k%14=5 ∧ pickup x k=true) :=
  ⟨detects p s cut,receiving _ _ _⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Bare
