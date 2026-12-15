import Rule30.HiddenTileBufferCell

/-! The operation below is a diagnostic on a separate orbit.
It changes at most one site in the reached row. All subsequent
commands have the same packets and controls as the original. -/
namespace Rule30.HiddenTile.Buffer
open Ruler (frame)
open Restart (realized)
open Register (detector)

def clearAt (x : Row) (j : Int) := Register.set (run x 782) (j-119) false

variable {x y : Row} {j : Int} {n : Nat} {e : Bool} {a : Command} {as rs : List Command}

theorem Ready.advanceClear (p : Ready x j e a y) (l : a.clear=false) :
    Signal (run (clearAt x j) 48) (j-141) false ∧ ∀ i, i<j-141 → run (clearAt x j) 48 i=y i := by
  have h := p.loaded
  rw [l] at h
  obtain ⟨q,w⟩ := h.clear
  rw [show j-124+5=j-119 by omega] at q w
  have g := position w
  rw [show j-124-65+↑(48:Nat)=j-141 by omega] at g
  refine ⟨g,?_⟩
  apply realized (t:=0) (d:=48) (c:=tone false)
  · intro i hi
    rw [run,clearAt,Register.set,if_neg (by omega),p.lower _ (by omega),window,
      if_pos (by omega),l]
  intro t ht
  rw [Nat.zero_add,show j-141-↑(48:Nat)-↑(0:Nat)=j-124-65 by omega]
  exact q t ht

theorem State.cleared (p : State x n e (a::rs)) (l : a.clear=false) :
    State (run (clearAt x (origin n (a::rs).length)) 48) n false rs := by
  have h := p.ready.advanceClear l
  rw [show origin n (a::rs).length-141=origin n rs.length by
    unfold origin;rw [List.length_cons];omega] at h
  exact h

theorem State.remaining (p : State x n e (a::rs)) (l : a.clear=false)
    (m : margin (a::rs).length≤n) (t : Nat) :
    detector.fires (run (clearAt x (origin n (a::rs).length)) t) ↔
      t=48+duration rs.length+endTime n+1 ∧ applyAll false rs=true := by
  have z := (p.cleared l).complete
  rw [←run_add] at z
  by_cases h : t<48+duration rs.length
  · exact iff_of_false (z.quiet (by unfold duration;unfold margin at m;rw [List.length_cons] at m;omega) h)
      (by omega)
  let v := t-(48+duration rs.length)
  rw [show t=48+duration rs.length+v by unfold v;omega,run_add,
    z.correct (by unfold margin at m;omega)]
  constructor <;> rintro ⟨u,b⟩ <;> exact ⟨by omega,b⟩

def tickAt (as : List Command) := duration as.length+782

def siteAt (as rs : List Command) :=
  origin (margin (as.length+(rs.length+1))) (rs.length+1)-119

def intervention (x : Row) (as rs : List Command) (t : Nat) : Row :=
  if t≤tickAt as then run x t
  else run (Register.set (run x (tickAt as)) (siteAt as rs) false) (t-tickAt as)

theorem State.exposed (p : State x (margin (as++a::rs).length) e (as++a::rs)) :
    run x (tickAt as) (siteAt as rs)=(applyAll e as || a.data) ∧
    run x (duration as.length+830) (siteAt as rs-17)=a.next (applyAll e as) := by
  have z := (across as p).ready.live
  rw [←run_add,←run_add,List.length_append,List.length_cons] at z
  unfold siteAt tickAt
  rw [show origin (margin (as.length+(rs.length+1))) (rs.length+1)-119-17=
      origin (margin (as.length+(rs.length+1))) (rs.length+1)-136 by omega]
  exact z

theorem State.test (p : State x (margin (as++a::rs).length) e (as++a::rs))
    (l : a.clear=false) (t : Nat) :
    detector.fires (intervention x as rs t) ↔
      t=read (as++a::rs).length ∧ applyAll false rs=true := by
  rw [intervention]
  split
  · rename_i h
    rw [p.correct]
    have q : t≠read (as++a::rs).length := by
      unfold read duration
      unfold tickAt duration at h
      rw [List.length_append,List.length_cons]
      omega
    exact iff_of_false (fun h => q h.1) (fun h => q h.1)
  rename_i h
  have g := (across as p).remaining l (by unfold margin;rw [List.length_append];omega) (t-tickAt as)
  rw [clearAt,←run_add,List.length_append,List.length_cons] at g
  rw [List.length_append,List.length_cons,siteAt,tickAt]
  unfold tickAt at g h
  rw [g]
  unfold read duration
  unfold duration at h
  constructor <;> rintro ⟨u,b⟩ <;> exact ⟨by omega,b⟩

end Rule30.HiddenTile.Buffer
