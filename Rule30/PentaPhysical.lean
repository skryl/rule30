import Rule30.PentaObserver

/-! A one-cell empty test at each externally scheduled visit.
A retry can be arbitrarily late. The raw bit is the entire decision,
but an observer still has to find the correct visits. -/
namespace Rule30.Penta.Observer
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line)
open TrackOrigin (board literal)
set_option Elab.async false

/-- An optional small header for checking raw Rule 30 orbits.
This variant leaves the whole program in the external reader. -/
def marker : CTS.Program := ⟨1,by decide,fun _ => []⟩

theorem simple (w : Word) : (literal marker).data w=[true,false]++w++[false,true] := by
  have g : data marker=[false] := by
    simp [data,width,widths,marker,signals,body,List.ofFn_succ]
  rw [(TrackOrigin.compact marker w).2.2,g]
  simp [List.append_assoc]

theorem full (P w : Tape) :
    let e := literal (Binary.source P)
    e.left.bits=[false] ∧ e.right.bits=[false] ∧ e.data (Binary.input w)=
      [true,false]++Binary.encode w++data (Binary.source P)++[true] :=
  TrackOrigin.compact _ _

variable (c p : CTS.Program) (w : Word)

def detected := ∃n,alarm c p w n 0=true
def permanent := ∃i,∀n,i≤n → ∀k,alarm c p w n k=true

theorem detected_iff :
    detected c p w ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  change (∃n,alarm c p w n 0=true) ↔ ∃n,line p w n=[]
  exact exists_congr fun _ => actual ..

theorem stable {n : Nat} (h : line p w n=[]) {m : Nat} (l : n≤m) (k : Nat) :
    alarm c p w m k=true := by
  rw [actual]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction r with
  | zero => exact h
  | succ r ih => rw [←Nat.add_assoc,HiddenTile.Ivy.Fifo.tick,ih];rfl

theorem permanent_iff :
    permanent c p w ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨n,a⟩
    exact (detected_iff ..).mp ⟨n,a n (Nat.le_refl n) 0⟩
  rintro ⟨n,h⟩
  exact ⟨n,fun _ l => stable c p w (n:=n) h l⟩

theorem cofinal (service : Nat → Prop) (live : ∀i,∃m,i≤m ∧ service m)
    (rounds : Nat → Nat) (cut : Nat) :
    (∃m,cut≤m ∧ service m ∧ alarm c p w m (rounds m)=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨m,_,_,h⟩
    exact ⟨m,(actual ..).mp h⟩
  rintro ⟨n,h⟩
  obtain ⟨m,l,e⟩ := live (max n cut)
  exact ⟨m,by omega,e,stable c p w (n:=n) h (by omega) _⟩

theorem penta (P v : Tape) :
    permanent c (Binary.source P) (Binary.input v) ↔ drains P ⟨0,v⟩ :=
  (permanent_iff ..).trans (Binary.correct P v)

end Rule30.Penta.Observer
