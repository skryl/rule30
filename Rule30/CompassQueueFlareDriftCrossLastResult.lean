import Rule30.CompassQueueFlareDriftCrossLastCode

/-! The physical edit is exactly a change to the remaining source queue. No further intervention or free choice is needed to produce the continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Last
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Scan (pairs zeros low high source)
open Duet (Cfg Word)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {a b c : Bool} {u v w : Word} {d f g : Cfg}

variable {r s k : Nat}
open Scan.Switch (arrive testAt)
open Bell.Crest.Scan.Relay (Contact)
open Center.Reverse (word)

def continuation (n : Nat) (a b c : Bool) :=
  single (path (last n) a b c (testAt (last n)) 10)

theorem accepted (b : Bool) : Halts CTS.next CTS.halted (single b) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨1,(by rfl)⟩ rfl
  apply iff_of_false _ (by decide)
  exact fun ⟨j,h⟩ => (lastStep true).always (fun i => ((Scan.forever 0).2 i).1) j h

theorem suffix (n : Nat) (a b c : Bool) :
    let k := last n
    let d := continuation n a b c
    let f := sensor k a b c
    d=single (value a b c) ∧
    ((∃t,double f t) ↔ Halts CTS.next CTS.halted d) ∧
    (Halts CTS.next CTS.halted d →
      First (fun j => CTS.halted (see k a b c j)) 1 ∧
      First (double f) (testAt k+15)) ∧
    (∀j, (j≤1 ∨ ¬Halts CTS.next CTS.halted d) → see k a b c j=stepN d j) := by
  have h : 0<last n := by unfold last;omega
  dsimp only [continuation]
  rw [pin h,accepted]
  cases v : value a b c
  · obtain ⟨u,z,f,g⟩ := emptyAt h v
    rw [advance,checkAt] at g
    refine ⟨rfl,iff_of_true ⟨_,g.1⟩ rfl,fun _ => ⟨f,g⟩,?_⟩
    intro j e
    have g0 : j≤1 := e.resolve_right (fun f => f rfl)
    rcases (show j=0 ∨ j=1 by omega) with i|i <;> subst j
    · exact u
    exact z
  obtain ⟨u,z⟩ := forever h v
  exact ⟨rfl,iff_of_false (fun ⟨t,g⟩ => u.absent _ g) (by decide),
    fun p => False.elim ((by decide : true≠false) p),fun j _ => (z j).1⟩

theorem original (n : Nat) (a b : Bool) (j : Nat) :
    stepN (continuation n a b false) j=Scan.source (tape n a b) (last n+j) := by
  rw [(suffix n a b false).1,value,Bool.xor_false,←bitAt]
  exact (splitAt _ _ _).symm

theorem swap (n : Nat) (a b : Bool) :
    let k := last n
    let x := code.row (tape n a b)
    let y := path k a b true
    let t := testAt k
    (∀u<t,y u=run x u) ∧ y t=Copy.flip (run x t) 10 ∧
    (∀u,y (t+u)=run (y t) u) ∧
    continuation n a b true=single (!(run x t 10)) ∧
    ((∃u,double (sensor k a b true) u) ↔ ¬empty (tape n a b)) := by
  dsimp only
  rw [installed]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u l
    simp [path,Nat.not_le_of_lt l]
  · simp [path,changed,run]
  · intro u
    simp [path,run,Nat.add_sub_cancel_left]
  · rw [continuation];simp [path,changed,Copy.flip,run]
  rw [(suffix n a b true).2.1,(suffix n a b true).1,accepted,
    value,Bool.xor_true]
  have u : empty (tape n a b) ↔ highBit a b=false := by
    rw [empty,←intrinsic (w:=tape n a b) ⟨n,a,b,rfl⟩,installed]
    have z := (suffix n a b false).2.1
    rw [(suffix n a b false).1,accepted,value,Bool.xor_false] at z
    exact z
  rw [u]
  cases highBit a b <;> decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Last
