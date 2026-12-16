import Rule30.PentaSpliceChimeTag

/-! Physical head values, actual exhaustion and the first report.
No tape length or date is supplied to the monitor. A report after
the first is a continuation of the register dynamics only. -/
namespace Rule30.Penta.Splice.Chime
open CTS (Config halted)
set_option Elab.async false
variable {m : Nat → Row} {v : Nat → Bool × Bool} {k : Nat}

def alarm (test : Bool × Bool → Bool) (m : Nat → Row) (t : Nat) : Bool :=
  match read m t with
  | none => false
  | some a => test a

def Quiet (test : Bool × Bool → Bool) (m : Nat → Row) (t : Nat) :=
  ∀j,j<t → alarm test m j=false

def First (test : Bool × Bool → Bool) (m : Nat → Row) (t : Nat) :=
  Quiet test m t ∧ alarm test m t=true

theorem Sync.sounds (h : Sync m v) (test : Bool × Bool → Bool) (t : Nat) :
    alarm test m t=true ↔ ∃i,t=65*i+13 ∧ test (v i)=true := by
  rw [alarm,h.every]
  by_cases e : t%65=13
  · rw [if_pos e]
    constructor
    · exact fun q => ⟨t/65,by omega,q⟩
    rintro ⟨i,g,l⟩
    rw [show t/65=i by omega]
    exact l
  rw [if_neg e]
  exact ⟨fun a => by contradiction,by rintro ⟨i,g,_⟩;omega⟩

theorem Sync.resting (h : Sync m v) (test : Bool × Bool → Bool) (k : Nat) :
    Quiet test m (65*k+13) ↔ ∀i,i<k → test (v i)=false := by
  constructor
  · intro q i g
    have a := q (65*i+13) (by omega)
    rw [alarm,h.output i (by decide),if_pos rfl] at a
    exact a
  intro q t g
  cases l : alarm test m t with
  | false => rfl
  | true =>
    obtain ⟨i,e,a⟩ := (h.sounds test t).mp l
    rw [q i (by omega)] at a
    contradiction

namespace Source
variable {u : Source} {d : Bool}

def movie (u : Source) (d : Bool) := run (u.tape.begin d)

theorem literal (h : u.Clear d k) :
    (u.atStep d (2*k)).tape.head?=some (u.movie d (65*k) (7-27*↑k)) ∧
    (u.atStep d (2*k+1)).tape.head?=some (u.movie d (65*k+1) (6-27*↑k)) := by
  have s := u.tape.runAt d k
  have q := Bell.Tag.complement (x:=walk (u.tape.begin d) k) (i:=0)
    (y:=u.tape.store k) (d:=u.tape.stateAt d k) (by rw [show Bell.focus (walk (u.tape.begin d) k) 0=walk (u.tape.begin d) k by funext j;simp [Bell.focus]];exact s)
  rw [Int.zero_add,Int.zero_add,position] at q
  rw [nextAt,reached _ _ _ h,movie,←show walk (u.tape.begin d) k 7=
    run (u.tape.begin d) (65*k) (7-27*↑k) by rfl,q.1,q.2]
  exact u.head d k

theorem stopped (h : halted (u.atStep d k)) :
    halted (u.atStep d (k+1)) := by
  rw [nextAt,CTS.next,show (u.atStep d k).tape=[] from h]
  exact h

theorem empty (u : Source) (d : Bool) (k : Nat) :
    halted (u.atStep d (2*k)) ↔ ∃i,i<k ∧ u.ring d i=true := by
  induction k with
  | zero =>
    change halted (u.atStep d 0) ↔ _
    rw [first]
    simp [halted,stage,cfg,Bell.Tag.pair]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega]
    by_cases g : ∃i,i<k ∧ u.ring d i=true
    · refine ⟨fun _ => ?_,fun _ => stopped (stopped (ih.mpr g))⟩
      obtain ⟨i,a,b⟩ := g
      exact ⟨i,by omega,b⟩
    have c : u.Clear d k := by
      intro i l
      cases q : u.ring d i
      · rfl
      exact False.elim (g ⟨i,l,q⟩)
    rw [nextAt,nextAt,reached _ _ _ c,pairStep]
    constructor
    · intro e
      refine ⟨k,by omega,?_⟩
      split at e
      next a => exact a
      next => contradiction
    rintro ⟨i,l,a⟩
    by_cases b : i=k
    · subst i;rw [if_pos a];rfl
    exact False.elim (g ⟨i,by omega,a⟩)

theorem empties (u : Source) (d : Bool) :
    Halts CTS.next halted (u.start d) ↔ ∃t,alarm u.test (u.movie d) t=true := by
  have s : Sync (u.movie d) (pair u.tape d) := normal _ _
  constructor
  · rintro ⟨i,g⟩
    have e : halted (u.atStep d (2*((i+1)/2))) := by
      by_cases q : i%2=0
      · rw [show 2*((i+1)/2)=i by omega];exact g
      rw [show 2*((i+1)/2)=i+1 by omega];exact stopped g
    obtain ⟨j,_,a⟩ := (u.empty d _).mp e
    exact ⟨_,(s.sounds _ _).mpr ⟨j,rfl,a⟩⟩
  rintro ⟨t,a⟩
  obtain ⟨i,_,b⟩ := (s.sounds _ _).mp a
  exact ⟨_,(u.empty d (i+1)).mpr ⟨i,by omega,b⟩⟩

theorem beginEmpty (u : Source) (d : Bool) (k : Nat) :
    First u.test (u.movie d) (65*k+13) ↔
    (∀i,i<2*(k+1) → ¬halted (u.atStep d i)) ∧ halted (u.atStep d (2*(k+1))) := by
  have s : Sync (u.movie d) (pair u.tape d) := normal _ _
  rw [First,s.resting,alarm,s.output k (by decide),if_pos rfl]
  change u.Clear d k ∧ u.ring d k=true ↔ _
  constructor
  · rintro ⟨c,q⟩
    refine ⟨?_,(u.empty d _).mpr ⟨k,by omega,q⟩⟩
    intro i l e
    obtain ⟨a,b⟩ := literal (u:=u) (d:=d) (k:=i/2) (fun j v => c j (by omega))
    unfold halted at e
    by_cases g : i%2=0
    · rw [show 2*(i/2)=i by omega,e] at a; contradiction
    rw [show 2*(i/2)+1=i by omega,e] at b;contradiction
  rintro ⟨l,e⟩
  have g := mt (u.empty d k).mpr (l _ (by omega))
  constructor
  · intro i v
    cases q : u.ring d i
    · rfl
    exact False.elim (g ⟨i,v,q⟩)
  obtain ⟨i,v,a⟩ := (u.empty d _).mp e
  by_cases b : i=k
  · exact b ▸ a
  exact False.elim (g ⟨i,by omega,a⟩)

theorem compiled (u : Source) (d : Bool) :
    let x := (u.tape.compile 0 u.r (fun w => w.headD false)).row [d]
    (Halts CTS.next halted (u.start d) ↔ ∃t,alarm u.test (run x) t=true) ∧
    (∀i,u.Clear d i →
      (u.atStep d (2*i)).tape.head?=some (run x (65*i) (7-27*↑i)) ∧
      (u.atStep d (2*i+1)).tape.head?=some (run x (65*i+1) (6-27*↑i))) := by
  rw [u.loop.built]
  exact ⟨u.empties d,fun _ => literal⟩

end Source
end Rule30.Penta.Splice.Chime
