import Rule30.QueueVetoClashTape

/-! The actual head at the common phase-three command is a
one exactly when the original source eventually empties. The
entire local response fits inside the resulting zero write. -/
namespace Rule30.QueueVeto.Clash
open Compare (Pairs same Board)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin (X Y)
open ForwardLoom.Bobbin.Fifo (State Digit Tape scan children send phase sweep printed load turn turns)
open ForwardLoom.Bobbin.Fifo.Clash (nums chunk tags)
open Rotor.Front.Pair.Compass.Queue.Binary (age body)
open Bobbin (program)
set_option maxRecDepth 8192
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare.Focus.Path (live)

def board (ps : Pairs) (k : Nat) : Board where
  ps := ps
  index := index ps.length
  width := extent ps.length
  k := k
  room := by rw [growth];omega

variable (ps : Pairs) (k : Nat)

theorem head : ∃ u,tape ps=same ps::u := by
  rw [tape,after]
  cases q : same ps
  · have g : bad ps≠0 := fun e => (by decide : false≠true) (q.symm.trans ((measure ps).2.mpr e))
    obtain ⟨n,h⟩ : ∃n,80*bad ps=n+1 := ⟨80*bad ps-1,by omega⟩
    rw [h,low,List.replicate_succ]
    exact ⟨_,rfl⟩
  rw [(measure ps).2.mp q,Nat.mul_zero]
  exact ⟨_,rfl⟩

theorem active : live program (input ps) (index ps.length+1) := by
  intro i l e
  have g := ForwardLoom.Bobbin.blank (input ps) i (index ps.length-i) e
  rw [Nat.add_sub_of_le (by omega)] at g
  change (current ps (index ps.length)).tape=[] at g
  obtain ⟨u,h⟩ := head ps
  rw [selected,h] at g
  cases g

theorem matchesAt : (board ps k).Matches (input ps) := by
  refine ⟨active ps,?_,?_⟩
  · change ∃u, (current ps (index ps.length)).tape=same ps::u
    rw [selected];exact head ps
  change (current ps (index ps.length)).tape.length≤extent ps.length
  rw [selected,tapeLength];exact Nat.le_refl _

theorem update :
    let i := index ps.length
    ∃u, (current ps i).tape=same ps::u ∧
      (current ps (i+1)).tape=if same ps then u++[false] else u := by
  obtain ⟨u,h⟩ := head ps
  have e := (selected ps).trans h
  let i := index ps.length
  have t : HiddenTile.Ivy.Fifo.table program i=[false] := by
    have q : HiddenTile.Ivy.Fifo.cursor program i=⟨3,by decide⟩ := by
      apply Fin.ext;change index ps.length%5=3;rw [growth];omega
    rw [HiddenTile.Ivy.Fifo.table,q];rfl
  refine ⟨u,e,?_⟩
  change HiddenTile.Ivy.Fifo.line program (input ps) (i+1)=_
  rw [HiddenTile.Ivy.Fifo.tick,t,
    show HiddenTile.Ivy.Fifo.line program (input ps) i=same ps::u from e]
  cases same ps <;> rfl

theorem written :
    Stops ps ↔ ∃u, (current ps (index ps.length)).tape=true::u ∧
      (current ps (index ps.length+1)).tape=u++[false] := by
  obtain ⟨u,h,d⟩ := update ps
  rw [halts]
  constructor
  · intro a
    rw [a] at h d
    exact ⟨u,h,d⟩
  rintro ⟨v,e,_⟩
  exact (List.cons.inj (h.symm.trans e)).1

theorem emit (n : Nat) : Queue.Binary.emit program (index n) true=[false] := by
  have e : Queue.phase program (3*index n)=⟨3,by decide⟩ := by
    apply Fin.ext
    change 3*index n/3%5=3
    rw [growth];omega
  rw [Queue.Binary.emit,Queue.production,e];rfl

theorem answer (g : same ps=true) : tape ps=pattern++children (last ps) := by
  rw [tape,after,remain,(measure ps).2.mp g,Nat.mul_zero]
  change (pattern++children (last ps))++[] = _
  rw [List.append_nil]

theorem reserve (g : same ps=true) :
    2^extent ps.length+1082400≤body (tape ps) := by
  have m := tapeLength ps
  have h := (Queue.Binary.bounds (children (last ps))).1
  rw [answer ps g,List.length_append] at m
  rw [←m,answer ps g,Queue.Binary.appended,Nat.pow_add,
    show pattern.length=32 from rfl,show body pattern=4296049696 from rfl,
    show 2^32=4294967296 from rfl]
  omega

theorem inTime (g : Stops ps) (l : k≤541199) :
    (board ps k).trigger+72<Board.commandAt (input ps) (index ps.length+1) := by
  have h := (halts ps).mp g
  refine (matchesAt ps k).inTime h ?_ ?_ ?_
  · change (current ps (index ps.length)).tape.length=extent ps.length
    rw [selected,tapeLength]
  · change 2^extent ps.length+2*k+2≤body (current ps (index ps.length)).tape
    rw [selected]
    have := reserve ps h
    omega
  change 0<body (Queue.Binary.emit program (index ps.length) true)
  rw [emit];decide

end Rule30.QueueVeto.Clash
