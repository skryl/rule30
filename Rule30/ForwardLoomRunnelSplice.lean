import Rule30.ForwardLoomRunnelLayers

/-! At every smaller substitution depth the left computation
returns to phase 3 immediately before a remaining active three.
Raising just site 7 there adds one to the accumulated phase.
The entire unprocessed suffix preserves the discrepancy until
a fixed store and judge send it into the veto phase. -/
namespace Rule30.ForwardLoom.Runnel
open HiddenTile.Holly (Phase)
open HiddenTile.Ivy.Fifo (Word)
open Bobbin.Fifo.Depth (tree)
open Plait (period6)

def tip (r : Nat) := symbols (initialPart r)
def editTime (r : Nat) := period6*(4*width r+1)
def fall (d : Nat) (w : Word) (tail : Script) :=
  symbols w ++ [.store] ++ symbols (piece d true) ++ [.judge] ++ tail

variable {x : Row} {d i j r n : Nat} {v : Script} {w : Word}

theorem spent (r : Nat) : time (tip r)=editTime r := by
  rw [time,tip,symbols,List.length_map,length,editTime]

theorem firstGroup (d i : Nat) :
    stationAt d (tree (i+d)) 0=symbols (piece d true) := by
  obtain ⟨w,h⟩ := Plait.first i
  have a : Plait.label (i+1) 0=true := by rw [Plait.label,Plait.labels,h];rfl
  rw [stationAt,indexed,a,panel,width,Nat.sub_self,List.replicate_zero,List.append_nil]

theorem frontTrack (d i j : Nat) (l : 0<n) :
    ∃v,track d i j n=fall d (piece d true) v := by
  obtain ⟨w,e⟩ := afterBlock d (tree (i+d)) (tree (j+d)) l
  rw [scan,List.nil_append,block,firstGroup,firstGroup] at e
  exact ⟨w,e⟩

theorem still (d : Nat) (w : Word) (v : Script) :
    execute (fall d w v) 6=execute v 6 := by
  rw [fall,append,append,append,append,veto]
  change execute v (move .judge (execute (symbols (piece d true)) 6))=_
  rw [veto]
  rfl

theorem next {w : Word} (e : piece d true=initialPart r++w) :
    execute (symbols w) 3=0 ∧ execute (symbols w) 0=2 := by
  have a := letter d true 3
  rw [e,symbolsAppend,append,zero] at a
  refine ⟨a,?_⟩
  change execute (symbols w) (move .one 3)=_
  rw [swap,a]
  rfl

theorem verdicts (e : piece d true=initialPart r++w) (p : execute v 6=0) :
    execute (fall d w v) 0=0 := by
  rw [fall,append,append,append,append,(next e).2,letter]
  exact p

theorem cut (i : Nat) (h : r<d) (l : 0<n) :
    ∃s,track d i i n=tip r++s ∧ execute s 0=0 ∧ execute s 6=0 := by
  obtain ⟨v,a⟩ := frontTrack d i i l
  obtain ⟨w,e⟩ := initial h
  have p : execute v 6=0 := by
    have u := rejected d i i n
    rwa [a,still] at u
  refine ⟨fall d w v,?_,verdicts e p,(still _ _ _).trans p⟩
  rw [a,fall,fall,tip,e,symbolsAppend]
  simp only [List.append_assoc]

theorem Loaded.original (g : Loaded x d i i n) : Retry.First x (duration d n+952) := by
  have e := verdict d i i n
  rw [Plait.equal] at e
  rw [←runTime d i i]
  exact Ready.first g e

end Rule30.ForwardLoom.Runnel
