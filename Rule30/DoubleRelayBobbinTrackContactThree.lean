import Rule30.DoubleRelayBobbinTrackContactActivity
import Rule30.DoubleRelayBobbinTrackResidues

/-! Three literal Rule 30 cells at authenticated command openings.
Only the spacing in commands is constant. The times and sites depend
on the run and the moving observer still has to find the openings. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Contact
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def Low (size d : Nat) (x : Row) (n : Nat) :=
  ∃t,Open size d x n t ∧ run x (date d x n t) (site d x n t)=false

def Three (size d : Nat) (x : Row) :=
  ∃n,Low size d x n ∧ Low size d x (n+10) ∧ Low size d x (n+20)

def Gap (size d : Nat) (x : Row) (i j : Nat) :=
  i<j ∧ ∀k,i<k → k<j → ¬Low size d x k

def Succession (size d : Nat) (x : Row) :=
  ∃i j k t u v,Pulse size d x 2 i t ∧ Gap size d x i j ∧ Pulse size d x 4 j u ∧
    Gap size d x j k ∧ Pulse size d x 6 k v

variable {p : CTS.Program} {w : Word} {n m t u : Nat}
local notation "C" => CTS.initial p w
local notation "X" => Encoding.row (Queue.code p) w
local notation "D" => List.length (Queue.data p)

theorem low : Low p.size D X n ↔ High C n := by
  constructor
  · rintro ⟨t,o,v⟩
    have b : Pulse p.size D X (n%p.size) n t := ⟨o,rfl,v⟩
    exact (o.pulse.mp b).2
  intro h
  have g : Fires C (iterateSource CTS.next C n).phase.val n := ⟨rfl,h⟩
  obtain ⟨t,o,_,v⟩ := pulse.mpr g
  exact ⟨t,o,v⟩

theorem three : Three p.size D X ↔ ∃n,Triple C n := by
  simp only [Three,low,Triple]

theorem gap : Gap p.size D X n m ↔ Adjacent C n m := by
  simp only [Gap,low,Adjacent]

theorem pop (n r : Nat) : (∃t,Pulse p.size D X r n t) ↔ Pop C n r := by
  rw [pulse,Fires,Active,Pop,High,and_comm]

theorem succession : Succession p.size D X ↔ Sequence246 C := by
  constructor
  · rintro ⟨i,j,k,t,u,v,b,r,c,s,d⟩
    exact ⟨i,j,k,(pop _ _).mp ⟨t,b⟩,gap.mp r,(pop _ _).mp ⟨u,c⟩,
      gap.mp s,(pop _ _).mp ⟨v,d⟩⟩
  rintro ⟨i,j,k,b,r,c,s,d⟩
  obtain ⟨t,b⟩ := (pop _ _).mpr b
  obtain ⟨u,c⟩ := (pop _ _).mpr c
  obtain ⟨v,d⟩ := (pop _ _).mpr d
  exact ⟨i,j,k,t,u,v,b,gap.mpr r,c,gap.mpr s,d⟩

theorem Open.arranged (o : Open p.size D X n t) (z : Open p.size D X m u) (l : n≤m) :
    t≤u := by
  induction z with
  | start =>
    have b : n=0 := by omega
    subst n
    exact Nat.le_of_eq (o.unique .start)
  | @next i a b e r ih =>
    by_cases g : n≤i
    · exact Nat.le_trans (ih g) (Nat.le_add_right _ _)
    have d : n=i+1 := by omega
    subst n
    exact Nat.le_of_eq (o.unique (.next e r))

theorem Open.chronological (o : Open p.size D X n t) (z : Open p.size D X m u)
    (l : n<m) : date D X n t < date D X m u := by
  have h := o.arranged z (Nat.le_of_lt l)
  have d : 0<(Queue.board D X).P := (Queue.board D X).e.positive (Queue.board D X).i
  apply Nat.add_lt_add_of_le_of_lt h
  apply Nat.mul_lt_mul_of_pos_left _ d
  exact Nat.pow_lt_pow_of_lt (by decide) (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Contact

namespace Rule30.DoubleRelay.Bobbin.Track.Fixed
open Rotor.Front.Pair.Compass
set_option Elab.async false
variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem three :
    Contact.Three 8 (Queue.data source).length (encoding.row (input p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (Contact.three (p:=source) (w:=input p s)).trans (signal p s)

theorem pops :
    Contact.Succession 8 (Queue.data source).length (encoding.row (input p s)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (Contact.succession (p:=source) (w:=input p s)).trans (sequence p s)

end Rule30.DoubleRelay.Bobbin.Track.Fixed

namespace Rule30.DoubleRelay.Bobbin.Script
open Rotor.Front.Pair.Compass Track
set_option Elab.async false
variable {n : Nat} (p : Table n) (s : State n)

theorem three :
    Contact.Three 8 (Queue.data source).length (board p s) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (Contact.three (p:=source) (w:=input p s)).trans (signal p s)

theorem pops :
    Contact.Succession 8 (Queue.data source).length (board p s) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (Contact.succession (p:=source) (w:=input p s)).trans (sequence p s)

end Rule30.DoubleRelay.Bobbin.Script
