import Rule30.HiddenTileHollyPlate

/-! The input conversion creates no earlier alarm. The same two
literal words detect the same source event, delayed by 156 ticks. -/
namespace Rule30.HiddenTile.Holly.Home.Direct
open Queue (input tape Fits)
open Ivy.Fifo (line takeOne cursor)
open CTS (Program)

def feed (p : Program) : Feed := fun k i =>
  let w := takeOne (Ivy.Fifo.table p k) (tape (undo i))
  if tape (input w)=w then encode (input w) else 4

def Loaded (x : Row) (p : Program) (w : List Bool) := Ready x (feed p) (input w)
def date (k : Nat) := 156+anchor k

variable {x : Row} {p : Program} {w : List Bool} {f : Feed} {i : Value} {k t : Nat}

theorem cyclic (p : Program) : Repeats (feed p) 0 p.size := by
  refine ⟨p.positive,fun k _ => ?_⟩
  have e : cursor p (k+p.size)=cursor p k := Fin.ext (Nat.add_mod_right _ _)
  funext i
  rw [feed,feed,Ivy.Fifo.table,Ivy.Fifo.table,e]

theorem stateAt (a : Fits p w) (k : Nat) :
    state (feed p) 0 (encode (input w)) k=encode (input (line p w k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state,Nat.zero_add,ih,feed,restores,a k,←Ivy.Fifo.tick]
    exact if_pos (a (k+1))

theorem Ready.early (g : Ready x f i) (l : t<156) : ¬found x t := by
  intro h
  let d := 1121-t
  have e : t+d=1121 := by unfold d;omega
  apply conflict (label (encode i)) (d:=d) (by omega)
  · intro j
    have z := g.after.hears 0 (327+j.val) (by omega)
    rw [←h _ (by omega),←Nat.add_assoc,e]
    rw [←run_add,←Nat.add_assoc,show 156+anchor 0=1121 by decide] at z
    exact z
  intro _
  rw [←h _ (by omega),show t+(d-63)=1058 by omega]
  have z := g.after.blank 0
  rw [←run_add] at z
  exact z

theorem Loaded.vertical (g : Loaded x p w) (a : Fits p w) (t : Nat) :
    found x t ↔ ∃k,t=date k ∧ line p w k=[] := by
  by_cases u : t<156
  · constructor
    · exact fun q => False.elim (Ready.early g u q)
    rintro ⟨k,rfl,_⟩
    unfold date at u
    omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show 156≤t by omega)
  have e : found x (156+s) ↔ found (run x 156) s := by
    simp only [found,Nat.add_assoc,run_add]
  rw [e,(Ready.after g).decode]
  apply exists_congr
  intro k
  rw [stateAt a,reserved,(a k).empty,date,Nat.add_left_cancel_iff]

theorem Loaded.spatial (g : Loaded x p w) (a : Fits p w) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,t=date k ∧ line p w k=[] := by
  by_cases u : t<156
  · constructor
    · exact fun q => (g.vertical a t).mp (confirmed q)
    rintro ⟨k,rfl,_⟩
    unfold date at u
    omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show 156≤t by omega)
  rw [run_add,(Ready.after g).detect]
  apply exists_congr
  intro k
  rw [stateAt a,reserved,(a k).empty,date,Nat.add_left_cancel_iff]

theorem Loaded.missing (g : Loaded x p w) (a : Fits p w) (k : Nat) :
    run x (156+mark k) sensor=false ↔ line p w k=[] := by
  rw [run_add,(Ready.after g).pulse,stateAt a]
  simp [reserved,(a k).empty]

theorem Loaded.read (g : Loaded x p w) (a : Fits p w) (k : Nat) :
    let b := (encode (input (line p w k))).val
    run x (156+period*k) 4=b.testBit 2 ∧ run x (156+period*k) 6=b.testBit 1 ∧
    run x (156+period*k) 7=b.testBit 0 := by
  have h := (Ready.after g).stored k
  rw [stateAt a] at h
  rw [run_add]
  exact h

theorem fixedProgram (p : Program) :
    ∃e : Encoding,Pins e ∧ (∀w,Loaded (e.row w) p w) ∧ ∀w,Fits p w →
      (Halts CTS.next CTS.halted (CTS.initial p w) ↔ detector.eventually (e.row w)) := by
  obtain ⟨e,a,q⟩ := installation (cyclic p)
  refine ⟨e,a,q,fun w h => ?_⟩
  have g : Loaded (e.row w) p w := q w
  constructor
  · rintro ⟨k,b⟩
    exact ⟨date k,(g.spatial h _).mpr ⟨k,rfl,b⟩⟩
  rintro ⟨t,b⟩
  obtain ⟨k,_,c⟩ := (g.spatial h t).mp b
  exact ⟨k,c⟩

end Rule30.HiddenTile.Holly.Home.Direct
