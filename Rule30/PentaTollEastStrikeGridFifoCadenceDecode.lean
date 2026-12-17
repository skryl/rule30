import Rule30.PentaTollEastStrikeGridFifoCadenceSweep

/-! A fully finite listener. Two timing words determine the origin.
Two disagreements with the fixed periodic tails give a size bound.
Only then is a raw query or queue decision evaluated. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Needle
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Probe (fixedBoard)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1500

abbrev Task := Nat → Nat → Word → Bool

def observe (go : Task) (cut : Nat) (w : Word) :=
  (List.range w.length).any fun a =>
    guide 2 (cut+a) && !play w a &&
    ((List.range w.length).any fun b =>
      guide 6 (cut+b) && !play w b &&
      go cut (horizon (cut+a)+horizon (cut+b)) w)

def monitor (go : Task) (w : Word) :=
  (List.range w.length).any fun a =>
    (List.range w.length).any fun b =>
      decide (a<b) && spotted w a && spotted w b && observe go (start a b) w

def read := monitor assess

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem validated (go : Task) (cut t : Nat)
    (h : monitor go (segment (recording p s) cut t)=true) :
    ∃m,Entry.border p s≤m ∧ go cut m (segment (recording p s) cut t)=true := by
  simp only [monitor,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨i,_,j,_,⟨⟨r,f⟩,w⟩,o⟩ := h
  rw [origin r f w] at o
  simp only [observe,List.any_eq_true,List.mem_range,Bool.and_eq_true,
    Bool.not_eq_true',segmentLength] at o
  obtain ⟨a,l,⟨y,e⟩,b,u,⟨z,d⟩,g⟩ := o
  rw [segment,played _ _ _ l] at e
  rw [segment,played _ _ _ u] at d
  exact ⟨_,certified p s _ _ y e z d,g⟩

theorem eventual (go : Task) (cut : Nat) (g : ∀m,Entry.border p s≤m →
    ∃k,∀t,k≤t → go cut m (segment (recording p s) cut t)=true) :
    ∃k,∀t,k≤t → monitor go (segment (recording p s) cut t)=true := by
  obtain ⟨i,j,w,r,o⟩ := pair (fixedBoard p s) (Bare.installed p s) cut
  obtain ⟨a,v,y,e⟩ := diverge p s 2 (.inl rfl) cut
  obtain ⟨b,u,z,f⟩ := diverge p s 6 (.inr rfl) cut
  obtain ⟨k,d⟩ := g _ (certified p s a b y e z f)
  refine ⟨a+b+k+w+1,?_⟩
  intro t l
  obtain ⟨q,c,x⟩ := o t (by omega)
  simp only [monitor,List.any_eq_true,Bool.and_eq_true,List.mem_range,segmentLength,
    decide_eq_true_eq]
  refine ⟨i,by omega,j,q,⟨⟨r,c⟩,x⟩,?_⟩
  rw [origin r c x]
  simp only [observe,List.any_eq_true,List.mem_range,Bool.and_eq_true,
    Bool.not_eq_true',segmentLength]
  refine ⟨a-cut,by omega,⟨by rw [Nat.add_sub_of_le (by omega),y],?_⟩,
    b-cut,by omega,⟨by rw [Nat.add_sub_of_le (by omega),z],?_⟩,?_⟩
  · exact (segmentAt _ _ _ _ (by omega) (by omega)).trans e
  · exact (segmentAt _ _ _ _ (by omega) (by omega)).trans f
  rw [Nat.add_sub_of_le (show cut≤a by omega),Nat.add_sub_of_le (show cut≤b by omega)]
  exact d _ (by omega)

theorem sound (cut t : Nat) (h : read (segment (recording p s) cut t)=true) :
    Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨m,l,b⟩ := validated p s assess cut t h
  exact correct p s cut m t l b

theorem persistent (cut : Nat) (h : Halts (Two.step p) (Two.stopped p) s) :
    ∃k,∀t,k≤t → read (segment (recording p s) cut t)=true :=
  eventual p s assess cut (fun m l => sufficient p s cut m l h)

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
    ((∃t,read (segment (fun i => run x i (site i)) cut t)=true) ↔
      Halts (Two.step p) (Two.stopped p) s) ∧
    ((∃t,cut≤t ∧ Plate.alarm.fires (run x t)) ↔
      ∃k,k%14=5 ∧ pickup x k=true) :=
  ⟨detects p s cut,receiving _ _ _⟩

def locate (i : Int) (t : Nat) (b : Bool) : Task := fun cut m w =>
  let q := query cut m (i-t) t
  decide (q<cut+w.length) && (play w (q-cut)==b)

def bit (i : Int) (t : Nat) (b : Bool) := monitor (locate i t b)

theorem precise (cut u : Nat) (i : Int) (t : Nat) (b : Bool)
    (h : bit i t b (segment (recording p s) cut u)=true) :
    run (fixedBoard p s).x t i=b := by
  obtain ⟨m,l,e⟩ := validated p s (locate i t b) cut u h
  simp only [locate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,segmentLength] at e
  obtain ⟨c,g⟩ := cell p s cut m l i t
  exact ((segmentAt _ _ _ _ (Nat.le_of_lt c) e.1).trans g).symm.trans e.2

theorem spacetime (cut : Nat) (i : Int) (t : Nat) (b : Bool) :
    (∃u,bit i t b (segment (recording p s) cut u)=true) ↔ run (fixedBoard p s).x t i=b := by
  constructor
  · rintro ⟨u,h⟩
    exact precise p s cut u i t b h
  intro h
  suffices ∃k,∀u,k≤u → bit i t b (segment (recording p s) cut u)=true by
    obtain ⟨k,d⟩ := this
    exact ⟨k,d k (Nat.le_refl _)⟩
  apply eventual p s (locate i t b)
  intro m l
  obtain ⟨c,g⟩ := cell p s cut m l i t
  refine ⟨query cut m (i-t) t+1,?_⟩
  intro u y
  simp only [locate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,segmentLength]
  exact ⟨by omega,(segmentAt _ _ _ _ (Nat.le_of_lt c) (by omega)).trans (g.trans h)⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Needle
