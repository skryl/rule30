import Rule30.CompassBellCrestGrowthTiming

/-!
Every growth rate uses the same physical detector. Expanding the
input gives a linear patch for each fixed table. The live command
relation is single-valued, even through unbounded queue growth.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Growth
open Pulse (Word)
open Queue.Flare (first lit)
open Ribbon (trigger setHead)

def recode (e : Encoding) (f : Word → Word) : Encoding where
  left := e.left
  right := e.right
  start w := e.start (f w)
  data w := e.data (f w)

private theorem reindex (e : Encoding) (f : Word → Word) (w : Word) :
    (recode e f).row w=e.row (f w) := rfl

def code (q : Nat) := recode Ribbon.code (expand q)

def snapshot (q : Nat) (w : Word) (j : Nat) := run ((code q).row w) (time q w j)

theorem encoded (q : Nat) (w : Word) : (code q).row w=Ribbon.code.row (expand q w) :=
  reindex Ribbon.code (expand q) w

theorem budget (q : Nat) (w : Word) :
    (code q).left.bits.length=143 ∧ (code q).right.bits.length=1 ∧
    (code q).start w=9 ∧ ((code q).data w).length=4647+1606*(w.length+3*(w.length/3)*q) := by
  rw [←length]
  simp only [code,recode]
  exact Ribbon.budget (expand q w)

variable {q j k : Nat} {w : Word}

theorem seen (e : Before q w j) :
    trigger.fires (snapshot q w j) ↔ (target q).marked (state q w j) := by
  rw [snapshot,time,encoded]
  exact (Ribbon.marked (liveImage e)).trans (sameMark e).symm

theorem pin (e : Before q w (3*k+1)) :
    let x := snapshot q w (3*k+1)
    x 17=(state q w (3*k+1)).tape.head?.getD false ∧
    trigger.fires (setHead x true) ∧ first (setHead x true) 29 ∧
    (∀ t<11, ¬trigger.fires (run (setHead x false) t)) ∧
    (∀ t<40, ¬lit (run (setHead x false) t)) := by
  have a := liveImage e
  rw [atOne] at a
  dsimp only [snapshot,time]
  rw [atOne,sameHead e,encoded]
  exact Ribbon.wire17 a

def sim (q : Nat) : Simulation (@CTS.next (program q)) (target q).marked trigger where
  Rel s x := ∃ w j, Before q w j ∧ s=state q w j ∧ x=snapshot q w j
  finish := by
    rintro _ _ ⟨w,j,h,rfl,rfl⟩ m
    exact ⟨0,(seen h).mpr m⟩
  advance := by
    rintro _ _ ⟨w,j,h,rfl,rfl⟩ m
    have d := (pace q w j).1
    refine ⟨time q w (j+1)-time q w j,by omega,⟨w,j+1,h.next m,?_,?_⟩,?_⟩
    · rw [nextState]
    · rw [snapshot,snapshot,←run_add,Nat.add_sub_of_le (by omega)]
    intro t l
    rw [snapshot,←run_add,encoded]
    exact Ribbon.premature (liveImage (h.next m)) _ (by unfold time at *;omega)

theorem initial (q : Nat) (w : Word) :
    (sim q).Rel (CTS.initial (program q) w) ((code q).row w) :=
  ⟨w,0,fun _ l => by omega,rfl,by rw [snapshot,time,zero];rfl⟩

theorem immediate {s x} (h : (sim q).Rel s x) : trigger.fires x ↔ (target q).marked s := by
  obtain ⟨w,j,e,rfl,rfl⟩ := h
  exact seen e

theorem functional {s r x} (a : (sim q).Rel s x) (b : (sim q).Rel r x) : s=r := by
  obtain ⟨w,t,h,rfl,u⟩ := a
  obtain ⟨v,j,g,rfl,p⟩ := b
  have y := u.symm.trans p
  rw [snapshot,snapshot,encoded,encoded,Ribbon.encoded,Ribbon.encoded] at y
  obtain ⟨f,d⟩ := Ribbon.uniqueRow (Ribbon.currentNow (liveImage h))
    (Ribbon.currentNow (liveImage g)) y
  obtain rfl := injective f
  change time q w t=time q w j at d
  rcases Nat.lt_trichotomy t j with l|l|l
  · exact False.elim ((Nat.ne_of_lt (strict q w l)) d)
  · rw [l]
  exact False.elim ((Nat.ne_of_lt (strict q w l)) d.symm)

theorem localized (q : Nat) (w : Word) :
    trigger.eventually ((code q).row w) ↔
    Halts CTS.next (target q).marked (CTS.initial (program q) w) :=
  ((sim q).correct (initial q w)).symm

theorem lower (q : Nat) (w : Word) :
    Relay.alarm.eventually ((code q).row w) ↔
    Halts CTS.next (target q).marked (CTS.initial (program q) w) := by
  rw [←localized,encoded,Ribbon.localized,Ribbon.localNow]

theorem exact (q : Nat) (w : Word) (t : Nat) :
    Early.First ((code q).row w) 9 t ↔ ∃ j, Hit q w j ∧ t=time q w j := by
  rw [encoded,Ribbon.launch]
  rcases comparison q w with ⟨h,p⟩|⟨i,h,p⟩
  · constructor
    · rintro ⟨j,m,_⟩;exact False.elim (p j m.2)
    rintro ⟨j,m,_⟩;exact False.elim (h j m.2)
  constructor
  · rintro ⟨j,m,rfl⟩
    rcases Nat.lt_trichotomy j (3*offset q w i+1) with l|l|l
    · exact False.elim ((p.1 j l).2 m.2)
    · exact ⟨_,h,by rw [time,atOne,l]⟩
    exact False.elim ((m.1 _ l).2 p.2)
  rintro ⟨j,m,rfl⟩
  rcases Nat.lt_trichotomy j (3*i+1) with l|l|l
  · exact False.elim ((h.1 j l).2 m.2)
  · exact ⟨_,p,by rw [l,time,atOne]⟩
  exact False.elim ((m.1 _ l).2 h.2)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Growth
