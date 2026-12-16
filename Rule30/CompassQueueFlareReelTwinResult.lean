import Rule30.CompassQueueFlareReelTwinStates

/-! The autonomous four-input simulation starts on the first row of each three-row readout. At command eight exhaustion is followed by the horizontal detector one tick later and by the vertical detector two ticks later. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

open Packet (Has evolve)
variable {f : Nat → Row} {d k m i j t r s : Nat} {x : Row}
open Latch (Pool Round)
variable {a b : Bool}

def whenAt (f : Nat → Row) (j : Nat) := stamp f j-2
def localState (x : Row) := decode x (run x 1) (run x 2)
def represents (c : Cfg) (x : Row) :=
  c=localState x ∧ ∃a b j,allowed [a,b] j ∧ x=lane a b (whenAt (lane a b) j)

private theorem seq : ∀i : Fin 8,2≤contact i.val ∧
    contact i.val<(if i.val=7 then 17 else contact (i.val+1)) := by decide +kernel

theorem strong (f : Nat → Row) (j : Nat) : 2≤stamp f j := by
  rw [stamp]
  split
  · exact (seq ⟨j,by assumption⟩).1
  simp only [Latch.highAt,pairTime]
  split
  · omega
  split <;> omega

theorem ordered (f : Nat → Row) (j : Nat) : whenAt f j<whenAt f (j+1) := by
  have p := strong f j
  rw [whenAt,whenAt]
  suffices stamp f j<stamp f (j+1) by omega
  by_cases e : j<8
  · have a := (seq ⟨j,e⟩).2
    dsimp only at a
    by_cases h : j=7
    · subst j;exact of_decide_eq_true rfl
    rw [stamp,if_pos e,stamp,if_pos (by omega)]
    rw [if_neg h] at a
    exact a
  simp only [stamp,if_neg e,if_neg (show ¬j+1<8 by omega),Latch.highAt,pairTime]
  split <;> split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem monotone (f : Nat → Row) (l : i≤j) : whenAt f i≤whenAt f j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases g : i=j+1
    · rw [g];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (ordered f j))

theorem agree (l : allowed [a,b] j) :
    localState (lane a b (whenAt (lane a b) j))=source [a,b] j := by
  have p := strong (lane a b) j
  rw [←physical l,inspect,read,localState,whenAt]
  unfold lane
  rw [←run_add,←run_add,show stamp (run (row a b)) j-2+1=stamp (run (row a b)) j-1 by
    unfold lane at p;omega,Nat.sub_add_cancel (by unfold lane at p;omega)]

variable {c : Cfg}

theorem start (a b : Bool) : represents (CTS.initial program (init a b)) (code.row (init a b)) := by
  refine ⟨(initial a b).symm,a,b,0,.inl (Nat.zero_le _),?_⟩
  rw [encoded];rfl

theorem finish (r : represents c x) (h : CTS.halted c) : Full.detector.eventually x := by
  obtain ⟨rfl,a,b,j,l,rfl⟩ := r
  rw [agree l] at h
  have e : true ∉ [a,b] := fun u => nonempty (.inr u) h
  have p : ¬j<4*[a,b].length := fun u => nonempty (.inl u) h
  have d := l.resolve_right (by assumption)
  have g : j=8 := by simp only [List.length_cons,List.length_nil] at d p;omega
  have q : a=false ∧ b=false := by simpa using e
  obtain ⟨rfl,rfl⟩ := q
  subst j
  refine ⟨1,?_⟩
  rw [lane,←run_add]
  exact horizontal.1

theorem advance (r : represents c x) (h : ¬CTS.halted c) :
    ∃k : Nat,0<k ∧ represents (CTS.next c) (run x k) ∧
      ∀i<k,¬Full.detector.fires (run x i) := by
  obtain ⟨rfl,a,b,j,l,rfl⟩ := r
  rw [agree l] at h ⊢
  let f := lane a b
  have d := ordered f j
  have w : allowed [a,b] (j+1) := by
    by_cases e : true ∈ [a,b]
    · exact .inr e
    have p := l.resolve_right e
    have q : j≠4*[a,b].length := by
      rintro rfl
      rw [finished e] at h
      exact h rfl
    exact .inl (by omega)
  refine ⟨whenAt f (j+1)-whenAt f j,by omega,?_,?_⟩
  · change represents _ (run (run (row a b) (whenAt f j)) _)
    rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt d)]
    exact ⟨by rw [←successor];exact (agree w).symm,a,b,j+1,w,rfl⟩
  intro i u q
  change Full.detector.fires (run (run (row a b) (whenAt f j)) i) at q
  rw [←run_add] at q
  by_cases e : true ∈ [a,b]
  · have z : Latch.localStep (lane a b) := fun _ => rfl
    exact (quiet e).absent _ (z.observed q)
  have p : a=false ∧ b=false := by simpa using e
  obtain ⟨rfl,rfl⟩ := p
  have y := w.resolve_right e
  have g : j+1≤8 := y
  have bnd : whenAt f (j+1)≤15 := monotone f g
  exact horizontal.2 (whenAt f j+i) (by omega) q

def sim : Simulation (@CTS.next program) (@CTS.halted program) Full.detector :=
  ⟨represents,finish,advance⟩

theorem result (a b : Bool) :
    let x := code.row (init a b)
    let h := Halts CTS.next CTS.halted (CTS.initial program (init a b))
    (∀j,allowed [a,b] j → inspect (run x) j=source [a,b] j) ∧
    (h ↔ Full.detector.eventually x) ∧
    (h ↔ ∃t,double (trace x 2) t) := by
  dsimp only
  refine ⟨?_,sim.correct (start a b),?_⟩
  · rw [encoded];exact fun j l => physical l
  rw [encoded,init,halts]
  constructor
  · intro e
    have g : a=false ∧ b=false := by simpa using e
    obtain ⟨rfl,rfl⟩ := g
    exact ⟨17,stop.first.1⟩
  rintro ⟨t,w⟩ e
  exact (quiet e).absent t w

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin
