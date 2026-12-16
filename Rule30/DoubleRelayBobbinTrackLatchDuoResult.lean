import Rule30.DoubleRelayBobbinTrackLatchDuoArrival

/-! Two successive high dates suffice. The first can occur arbitrarily
late after success. The difference test ignores the common delay. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
open Rotor.Front.Pair.Compass

variable {P v : Word} {H : Prop} {i : Nat}

theorem six (h : Emitter P v H) (s : iterateSource CTS.next (initial P v) i=seed P) :
    Queue.body (expanded P v (pos P v (i+20)))%7=6 := by
  have f : i%8=0 := by rw [←Clock.phase h i,s];rfl
  obtain ⟨a,y⟩ := Edge.terminal s
  have z : original P v (i+20)=Weave.input [false] := y
  have e : expanded P v (rank P v (i+20))=Z 16 ++ Weave.input [false] := by
    rw [retained h,z,shift _ (i:=i+20) (j:=0) (by omega)]
    rfl
  have g : expanded P v (pos P v (i+20))=Weave.input [false] := by
    rw [pos,(source _ _ _).mpr a.1,pre,if_pos ⟨rfl,by omega⟩]
    exact Span.blanks (p:=program P) (w:=tape v) (n:=16) (t:=rank P v (i+20)) e
  rw [g]
  decide +kernel

theorem terminal (t : Tuned P) (h : Emitter P v H)
    (s : iterateSource CTS.next (initial P v) i=seed P) (lit : Bool) (d : Nat) :
    let y := mark P v lit d
    TrackChime.adjacent (pulses P v lit d) (y (i+20)) (y (i+34)) ∧
      y (i+20)%7=(d+left lit)%7 ∧ y (i+34)%7=(d+right lit)%7 := by
  have f : i%8=0 := by rw [←Clock.phase h i,s];rfl
  have a := (Edge.terminal s).1
  have g := (pattern t h a lit d).mpr (by
    rw [show (i+20)%8=4 by omega,show i+34-(i+20)=14 by omega]
    decide +kernel)
  have z : mark P v lit d (i+20)%7=(d+left lit)%7 := by
    have u := six h s
    rw [mark,date t h]
    cases lit <;> simp only [factor,left,Bool.false_eq_true,if_true,if_false] <;> omega
  exact ⟨(heard h lit d _ _).mpr a,z,(shift_pair z).mp g⟩

theorem persists (t : Tuned P) (h : Emitter P v H) (s : ¬H → Edge.Last P v)
    (lit : Bool) (d bound : Nat) :
    (∃a b,bound≤a ∧ TrackChime.adjacent (pulses P v lit d) a b ∧
      a%7=(d+left lit)%7 ∧ b%7=(d+right lit)%7) ↔ H := by
  constructor
  · rintro ⟨a,b,_,r,e,f⟩
    exact sound t h s (lit:=lit) (d:=d) (simple (lit:=lit) (d:=d) ⟨a,b,r,e,f⟩)
  intro y
  obtain ⟨i,z⟩ := h.stable y
  exact ⟨_,_,Nat.le_trans (by omega) (tick_bound h lit d (i+40*bound+20)),
    terminal t h (z bound).1 lit d⟩

theorem hit_iff (t : Tuned P) (h : Emitter P v H) (s : ¬H → Edge.Last P v)
    (lit : Bool) (d : Nat) : hits lit d (pulses P v lit d) ↔ H := by
  simpa only [hits,Nat.zero_le,true_and] using persists t h s lit d 0

theorem pair_iff (t : Tuned P) (h : Emitter P v H) (s : ¬H → Edge.Last P v)
    (lit : Bool) (d : Nat) : pair lit (pulses P v lit d) ↔ H :=
  ⟨sound t h s,fun y => simple ((hit_iff t h s lit d).mpr y)⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo
