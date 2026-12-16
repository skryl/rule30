import Rule30.PentaSpliceBellSimulation

/-! Locate every produced complementary pair and the exact terminal
command. Toggling a generated high instruction reverses the next
pair unconditionally. A later high operand is the only way to
lose this distinction at the alarm. -/
namespace Rule30.Penta.Splice.Bell.Tag
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false
variable {u v : Program} {x : Row} {d : Bool} {k : Nat}

def active (u : Program) (k : Nat) (d : Bool) := if saved u k d then 2*k else 2*k+1

theorem produces (l : k<u.length) (d : Bool) :
    let c := after u d (active u k d)
    c.tape.head?=some true ∧ (program u).rules c.phase=pair (saved u (k+1) d) := by
  have q := reached (Nat.le_of_lt l) d
  dsimp only
  rw [active,savedStep l]
  cases g : saved u k d
  · rw [if_neg (by decide),nextAt,q,g,stage,pair,tick (by unfold last;omega)]
    refine ⟨rfl,?_⟩
    simp only [cfg,Nat.mod_eq_of_lt (by unfold last;omega : 2*k+1<last u+1)]
    exact rule l 1 (by decide)
  rw [if_pos rfl,q,g,stage]
  refine ⟨rfl,?_⟩
  simp only [cfg,Nat.mod_eq_of_lt (by unfold last;omega : 2*k<last u+1)]
  exact rule l 0 (by decide)

theorem alive (u : Program) (d : Bool) (i : Nat) (h : i<2*u.length+2) :
    ¬CTS.halted (after u d i) := by
  let k := i/2
  have e := reached (k:=k) (u:=u) (by unfold k;omega) d
  intro a
  change (after u d i).tape=[] at a
  rcases (show i=2*k ∨ i=2*k+1 by unfold k;omega) with f|f
  · rw [f,e] at a
    contradiction
  have z := (head u k (saved u k d)).2
  rw [f,nextAt,e] at a
  rw [a] at z
  contradiction

theorem completed (u : Program) (d : Bool) :
    after u d (2*u.length+2)=
      if stateAt u d then cfg u 0 [] else retry u (last u) := by
  rw [nextAt,nextAt,reached (Nat.le_refl _),lastSaved,endStep]

theorem report (h : Ready x u d) (t : Nat) :
    first x t ↔ Halts CTS.next CTS.halted (source u d) ∧ due u.length+1=t := by
  obtain ⟨g,a⟩ := send h
  rw [classification]
  constructor
  · intro q
    have b := (Column.equivalence ((Pin.ready _).ready g)).mpr q.rings
    have r : Column.detects x ↔ stateAt u d=true := (Bell.record h).detects
    have y := r.mp b
    have l := (Pin.trigger (Pin.ready _) g (a.trans y)).unique q
    refine ⟨y,?_⟩
    unfold due Pin.due port at *
    unfold delay at *
    omega
  rintro ⟨y,rfl⟩
  have q := Pin.trigger (Pin.ready _) g (a.trans y)
  rwa [show delay u.length+2*(Pin.place (delay u.length)).toNat-2=due u.length+1 by
    unfold due Pin.due delay;omega] at q

theorem tuning (p b : Bool) (h : Ready x (u++(p,b)::v) d) :
    let w := u++(p,b)::v
    let n := w.length
    let A := history x n (single u.length) n
    let i := center n (u.length+1)
    let t := 65*(u.length+1)
    A t (i+7)=(!run x t (i+7)) ∧ A (t+1) (i+6)=(!run x (t+1) (i+6)) ∧
    ((sounds A ↔ ¬Column.detects x) ↔ retained v) := by
  let w := u++(p,b)::v
  let f := single u.length
  have l : u.length+1≤w.length := by simp [w]
  have a := registerPair f h l
  have c := registerPair off h l
  have r := (generated (u:=u) (p:=p) (b:=b) (v:=v) f h).2.2.2.2
  have s := (generated (u:=u) (p:=p) (b:=b) (v:=v) off h).2.2.2.2
  have z : tune f u=u := Eq.trans (b:=tune off u)
    (List.mapIdx_eq_mapIdx_iff.mpr (fun j g => by simp [f,single,off,Nat.ne_of_lt g]))
    (Bell.ordinary _)
  rw [z,show f u.length=true by simp [f,single],Bool.xor_true] at r
  rw [Bell.quiet,Bell.ordinary,off,Bool.xor_false] at s
  have e : op (!p) b (stateAt u d)=(!op p b (stateAt u d)) := by
    cases p <;> cases b <;> cases stateAt u d <;> decide
  dsimp only at a c ⊢
  rw [Bell.quiet] at c
  refine ⟨r.trans (e.trans (congrArg Bool.not s).symm),?_,Bell.causal p b h⟩
  rw [a.2,c.2,←a.1,←c.1,r,s,e]

end Rule30.Penta.Splice.Bell.Tag
