import Rule30.TrackLyricWestVeto

/-! The second input letter always supplies a productive start after
the initial expansion, so no supplied startup width is needed for either
universal eight-rule compiler. -/
namespace Rule30.TrackLyric.West.Empty
open HiddenTile.Ivy.Fifo (Word table)
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 1150

variable {p : CTS.Program} {w u : Word} {k : Nat}

theorem tailPrefix (p : CTS.Program) (w : Word) (k : Nat) :
    ∃v,line p w k=w.drop k++v := by
  change ∃v,HiddenTile.Ivy.Fifo.line p w k=w.drop k++v
  induction k with
  | zero => exact ⟨[],by rw [List.drop_zero,List.append_nil];rfl⟩
  | succ k ih =>
    obtain ⟨v,r⟩ := ih
    rw [HiddenTile.Ivy.Fifo.tick,r,←List.tail_drop]
    cases w.drop k with
    | nil => exact ⟨_,rfl⟩
    | cons b y =>
      cases b
      · exact ⟨v,rfl⟩
      exact ⟨v++table p k,by
        change ((y++v)++table p k)=_
        rw [List.append_assoc];rfl⟩

theorem charged (a : w.drop k=true::u) (h : 0<(table p k).length) :
    line p w k≠[] ∧ writing p w k := by
  obtain ⟨v,r⟩ := tailPrefix p w k
  rw [a,List.cons_append] at r
  change HiddenTile.Ivy.Fifo.line p w k=_ at r
  constructor
  · change HiddenTile.Ivy.Fifo.line p w k≠[]
    rw [r];simp
  change k+(HiddenTile.Ivy.Fifo.line p w k).length<
    k+1+(HiddenTile.Ivy.Fifo.line p w (k+1)).length
  rw [HiddenTile.Ivy.Fifo.tick,r]
  all_goals simp [HiddenTile.Ivy.Fifo.takeOne] <;> omega

theorem growing (g : produces p) (l : liveStart w) (d : 2≤k) : expanded p w k := by
  have z : w.length=tailAt p w 0 := by rw [tailAt,Nat.zero_add];rfl
  change w.length<tailAt p w k
  rw [z]
  obtain ⟨v,rfl|rfl⟩ := l
  · have r := (charged (w:=true::v) (k:=0) (u:=v) rfl g.1).2
    exact Nat.lt_of_lt_of_le r (earlier (by omega : 1≤k))
  have r := (charged (w:=false::true::v) (k:=1) (u:=v) rfl g.2).2
  exact Nat.lt_of_le_of_lt (lengthNext p (false::true::v) 0)
    (Nat.lt_of_lt_of_le r (earlier d))

theorem occurs (g : produces p) (l : liveStart w) (d : 2≤k)
    (a : w.drop k=true::u) (h : 0<(table p k).length) : ∃s,mark p w s := by
  have nz : w≠[] := by obtain ⟨v,rfl|rfl⟩ := l <;> simp
  obtain ⟨i,r⟩ := charged a h
  obtain ⟨s,o⟩ := Contact.opens (p:=p) (w:=w) (n:=k) i
  exact ⟨s,(address (growing g l d) nz (measured o).2).1,k,o,i,r⟩

theorem second (P : Word) (h : 1<w.length) :
    ∃s,mark (Shape.table P) (Weave.input w) s := by
  obtain ⟨a,y,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0<w.length))
  rw [List.length_cons] at h
  obtain ⟨b,u,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0<y.length))
  have period (m : Nat) : table (Shape.table P) (8+m)=table (Shape.table P) m := by
    unfold table
    exact congrArg (Shape.table P).rules (Fin.ext (Nat.add_mod_left 8 m))
  cases b
  · exact occurs (writes P) (prep (by simp)) (k:=8) (by decide)
      (u:=[false,false,false,false,false,false,false]++Weave.input u)
      (by cases a <;> rfl) (by rw [period 0];exact (writes P).1)
  exact occurs (writes P) (prep (by simp)) (k:=9) (by decide)
    (u:=[false,false,false,false,false,false]++Weave.input u)
    (by cases a <;> rfl) (by rw [period 1];exact (writes P).2)

theorem loaded {α : Type} (a : Track.Alphabet α) (c : Track.Controller α) (u : List α) :
    1<(a.input c u).length := by
  apply Nat.lt_of_lt_of_le _ (a.input_lower c u)
  have := a.base
  rw [Nat.succ_mul];omega

theorem receiver (P : Word) (h : 1<w.length) :
    let p := Shape.table P
    let v := Weave.input w
    listen p (mark p v) ((Queue.code p).row v) ↔
      Halts CTS.next CTS.halted (CTS.initial p v) :=
  listens (writes P) (prep (List.ne_nil_of_length_pos (by omega))) (second P h)

theorem fixedPulse (p : Two.CM.Table) (s : Two.CM.State) :
    let w := Fixed.input (Two.CM.program p) (Two.CM.start p s)
    listen Fixed.source (mark Fixed.source w) (Fixed.encoding.row w) ↔ Two.CM.Terminates p s :=
  (receiver Fixed.P
    (loaded (Weave.Counter.Small.symbols Universal.size)
      (Weave.Counter.Small.machine Universal.program)
      (Weave.Counter.Small.input
        (Fixed.start (Universal.number (Two.CM.program p) (Two.CM.start p s)))))).trans
    ((Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

theorem twinPulse (p : Two.CM.Table) (s : Two.CM.State) :
    let w := Twin.Fixed.seed (Two.CM.program p) (Two.CM.start p s)
    let q := Twin.Fixed.program
    listen q (mark q w) ((Queue.code q).row w) ↔ Two.CM.Terminates p s :=
  (receiver Twin.Fixed.P
    (loaded (Twin.symbols Universal.size) (Twin.controller Universal.program)
      (Twin.compact (Universal.initial (Two.CM.program p) (Two.CM.start p s))))).trans
    ((Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
      ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackLyric.West.Empty
