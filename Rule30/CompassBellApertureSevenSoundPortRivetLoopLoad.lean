import Rule30.CompassBellApertureSevenSoundPortRivetLoopFront

/-! A sparse replacement mask. Each requested low changes one
initial bit. The comparisons in between cost no further edits.
The first request wins regardless of every later bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Loop

abbrev Requests := Nat → Bool

def index (i : Int) := (-i).toNat/26
def load (q : Requests) : Row := fun i=>
  if i=pin (index i) ∧ q (index i)=true then !base i else base i

def Before (q : Requests) (j : Nat) := ∀i<j,q i=false
def Start (q : Requests) (j : Nat) := Before q j ∧ q j=true

variable {q : Requests} {j t : Nat}

theorem indexPin (j : Nat) : index (pin j)=j := by unfold index pin date;omega

theorem loaded (q : Requests) (j : Nat) : load q (pin j)= (base (pin j) ^^ q j) := by
  rw [load,indexPin]
  cases q j <;> simp

theorem right (a : Before q j) {i : Int} (g : pin j<i) : load q i=base i := by
  rw [load,if_neg]
  rintro ⟨e,u⟩
  exact Bool.false_ne_true ((a (index i) (by unfold pin date at *;omega)).symm.trans u)

theorem launches (a : Start q j) : Rightmost (load q) base (pin j) := by
  refine ⟨?_,fun _ g=>right a.1 g⟩
  rw [loaded,a.2]
  cases base (pin j) <;> decide

theorem idle (a : ∀i,q i=false) : load q=base := by
  funext i
  simp [load,a]

theorem onlyOne (q : Requests) (j : Nat) (a : ∀i,q i=decide (i=j)) :
    load q=change j := by
  funext i
  by_cases m : i=pin j
  · rw [m,loaded,(single j).1,a,decide_eq_true rfl]
    simp
  rw [(single j).2 _ m,load,if_neg]
  rintro ⟨e,g⟩
  rw [a,decide_eq_true_eq] at g
  exact m (e.trans (congrArg pin g))

theorem choose (a : ∃i,q i=true) : ∃j,Start q j := by
  obtain ⟨i,g⟩ := a
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases b : Before q i
    · exact ⟨i,b,g⟩
    unfold Before at b
    simp only [Classical.not_forall,not_imp,Bool.not_eq_false] at b
    obtain ⟨j,l,v⟩ := b
    exact ih _ l v

theorem first (h : Start q j) : Loss (load q) (date j) := breakAt admitted (launches h)

theorem exact (q : Requests) : alarm.eventually (load q) ↔ ∃i,q i=true := by
  constructor
  · rintro ⟨t,g⟩
    apply Classical.byContradiction
    intro a
    rw [idle (q:=q) (fun i=>Bool.eq_false_iff.mpr (fun u=>a ⟨i,u⟩))] at g
    exact noAlarm admitted _ g
  intro h
  obtain ⟨i,e⟩ := choose h
  exact ⟨_,(first e).hit⟩

theorem unique (a : Loss x t) (b : Loss x u) : t=u := by
  have f : ¬t<u := fun h=>b.first.2 _ h a.hit
  have g : ¬u<t := fun h=>a.first.2 _ h b.hit
  omega

theorem time (q : Requests) (t : Nat) :
    Loss (load q) t ↔ ∃j,Start q j ∧ t=date j := by
  constructor
  · intro g
    obtain ⟨i,h⟩ := choose ((exact q).mp ⟨_,g.hit⟩)
    exact ⟨i,h,unique g (first h)⟩
  rintro ⟨j,h,rfl⟩
  exact first h

theorem projection (h : Before q j) :
    Pins (run (load q) (26*j+24)) true (!q j) ∧
    run (load q) (date j) 0=(!q j) := by
  cases e : q j with
  | true =>
    have v : Start q j := ⟨h,e⟩
    exact ⟨by simpa using contact admitted (launches v) (Nat.le_refl j),(first v).low⟩
  | false =>
    have d : Before q (j+1) := by
      intro i l
      by_cases g : i=j
      · exact g.symm ▸ e
      exact h i (by omega)
    by_cases g : ∃i,q i=true
    · obtain ⟨k,w⟩ := choose g
      have a : j<k := by
        apply Classical.byContradiction
        intro f
        exact Bool.false_ne_true ((d k (by omega)).symm.trans w.2)
      have p := contact admitted (launches w) (Nat.le_of_lt a)
      have u := ((launches w).after (date j)).2 0 (by unfold pin date;omega)
      rw [decide_eq_true a] at p
      exact ⟨p,u.trans (active j).2.bit⟩
    rw [idle (q:=q) (fun i=>Bool.eq_false_iff.mpr (fun v=>g ⟨i,v⟩))]
    exact ⟨(active j).1,(active j).2.bit⟩

end Loop

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
