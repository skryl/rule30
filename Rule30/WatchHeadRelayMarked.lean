import Rule30.WatchHeadRelaySymbol

/-!
A report at any substep is sound, including inside a block.
The mask, its enabled control bit and the head bit suffice
without recognizing the start of a source instruction.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass.Pulse (Word)
open Plan (Target Slot)
open CTS (Config)

def Hit (p : Target) (x : Frame) := x.1%4=0 ∧ bit p x.1=true ∧ x.2.head?=some true
def Empty (x : Frame) := x.2=[]

theorem markLine (m : Bool) (v : List Slot) (i : Nat)
    (h : i<(lines m v).length) (a : i%4=0) : (lines m v)[i]=m := by
  induction v generalizing i with
  | nil => simp [lines] at h
  | cons s v ih =>
    have e : lines m (s::v)=piece m s++lines m v := by simp [lines]
    simp only [e] at h ⊢
    have l : (piece m s).length=4 := rfl
    by_cases g : i<(piece m s).length
    · rw [List.getElem_append_left g]
      have y : i=0 := by omega
      subst i;rfl
    rw [List.getElem_append_right (by omega)]
    exact ih _ _ (by omega)

theorem flag (p : Target) (i k : Nat) (l : k<size p) (a : k%4=0) :
    bit p (size p*i+k)=decide (phase p i=p.mark) := by
  rw [element _ _ _ l]
  exact markLine _ _ k _ a

theorem controls {p : Target} {v : Config p.prog} {x : Frame} (h : Linked p v x)
    {k : Nat} (l : k<size p) :
    (Hit p (run p x k) ↔ k%4=0 ∧ p.marked v) ∧
    (Empty (run p x k) ↔ CTS.halted v) := by
  obtain ⟨i,q,rfl⟩ := h
  rw [Target.marked,CTS.halted,q,enter]
  cases e : v.tape with
  | nil => simp [zero,quiet,Hit,Empty]
  | cons b w =>
    rw [cons]
    have g := before p (size p*i) k (size p) b (encode (size p) w) l
    dsimp only at g
    have r := four p i
    constructor
    · rw [Hit,g.1,g.2,List.head?_cons,show (size p*i+k)%4=k%4 by omega]
      by_cases a : k%4=0
      · rw [flag p i k l a,decide_eq_true_iff]
      simp [a]
    rw [Empty]
    constructor
    · intro d
      rw [d] at g
      exact False.elim (nomatch g.2)
    intro d;contradiction

theorem reach {p : Target} {v : Config p.prog} {x : Frame} (h : Linked p v x)
    (F : Config p.prog → Prop) (f : Frame → Prop)
    (start : ∀ {c y},Linked p c y → F c → f y)
    (sound : ∀ {c y k},Linked p c y → k<size p → f (run p y k) → F c) :
    Halts CTS.next F v ↔ Halts (step p) f x := by
  constructor
  · rintro ⟨m,a⟩
    exact ⟨size p*m,start (follows h m) a⟩
  rintro ⟨t,a⟩
  refine ⟨t/size p,sound (follows h (t/size p)) (Nat.mod_lt t (positive p)) ?_⟩
  rw [←add,Nat.div_add_mod]
  exact a

theorem report (p : Target) (u : Word) :
    Halts CTS.next p.marked (CTS.initial p.prog u) ↔ Halts (step p) (Hit p) (enter p 0 u) := by
  apply reach (begins p u)
  · intro c y h e
    exact ((controls h (positive p)).1).mpr ⟨rfl,e⟩
  intro c y k h l e
  exact (((controls h l).1).mp e).2

theorem drained (p : Target) (u : Word) :
    Halts CTS.next CTS.halted (CTS.initial p.prog u) ↔ Halts (step p) Empty (enter p 0 u) := by
  apply reach (begins p u)
  · intro c y h e
    exact ((controls h (positive p)).2).mpr e
  intro c y k h l e
  exact ((controls h l).2).mp e

end Rule30.HeadRelay
