import Rule30.ForwardLoomSpurCounter

/-! The input to the detector is one Boolean per deletion. The
phase is just an eight-command rhythm. Once it fires, no assumption
is needed about subsequent bits, even after the source empties. -/
namespace Rule30.ForwardLoom.Spur
open HiddenTile.Ivy
open HiddenTile.Ivy.Fifo (Word line config)
open DoubleRelay.Bobbin.Track.Binary (source input)
open DoubleRelay.Bobbin.Weave.Counter (Program)
set_option Elab.async false

abbrev Bits := Nat → Bool

def count (t : Fin 4) (b : Bits) : Nat → Meter
  | 0 => fresh
  | k+1 => tick t (count t b k) (mark (k%8) (b k))

def detects (t : Fin 4) (b : Bits) := ∃k,count t b k=none

def heads (p : CTS.Program) (w : Word) : Bits := fun k => (line p w k).headD false

variable {p : CTS.Program} {w : Word} {n : Nat}

theorem rhythm (e : p.size=8) (w : Word) (k : Nat) :
    pulse (config p w k)=mark (k%8) (heads p w k) := by
  by_cases h : line p w k=[]
  · unfold pulse heads
    rw [←Fifo.line,h];rfl
  rw [pulse,Fifo.phase h]
  have i : (Fifo.cursor p k).val=k%8 := by change k%p.size=_;rw [e]
  rw [i];rfl

theorem exact_count (e : p.size=8) (w : Word) (t : Fin 4) (k : Nat) :
    count t (heads p w) k=listen t (CTS.initial p w) fresh k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [count,last,ih,←Fifo.config,rhythm e]

theorem empty_fixed {k : Nat} (h : line p w k=[]) (m : Nat) :
    config p w (k+m)=config p w k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ,Fifo.config.succ,ih,CTS.next]
    rw [←Fifo.line,h]

theorem admitted (b : Bits) (t : Fin 4)
    (eq : ∀k,line p w k≠[] → b k=heads p w k) (e : p.size=8)
    (eventual : Halts CTS.next CTS.halted (CTS.initial p w) →
      fired t (CTS.initial p w)) (k : Nat) :
    count t b k=listen t (CTS.initial p w) fresh k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [count,last,ih,←Fifo.config]
    by_cases h : line p w k=[]
    · obtain ⟨j,u⟩ := eventual ⟨k,h⟩
      have latch : listen t (CTS.initial p w) fresh k=none := by
        rcases Nat.le_total j k with l|l
        · exact persists _ _ _ u l
        obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
        have a (d : Nat) : listen t (CTS.initial p w) fresh (k+d)=
            listen t (CTS.initial p w) fresh k := by
          induction d with
          | zero => rfl
          | succ d hd =>
            rw [Nat.add_succ,last,hd,←Fifo.config,empty_fixed h,pulse,←Fifo.line,h]
            rfl
        exact (a m).symm.trans u
      rw [latch,latched,latched]
    rw [eq k h,rhythm e]

theorem any_tail (p : Program (Fin n)) (s : Two.Config (Fin n)) (b : Bits)
    (eq : ∀k,line (source p) (input p s) k≠[] → b k=heads (source p) (input p s) k)
    (k : Nat) : count (control n) b k=listen (control n) (origin p s) fresh k :=
  admitted b _ eq rfl (raw_iff p s).mpr k

theorem exact_bits (p : Program (Fin n)) (s : Two.Config (Fin n)) (b : Bits)
    (eq : ∀k,line (source p) (input p s) k≠[] → b k=heads (source p) (input p s) k) :
    detects (control n) b ↔ Halts (Two.step p) (Two.stopped p) s := by
  rw [←counter,detects,fired]
  simp only [any_tail p s b eq]

end Rule30.ForwardLoom.Spur
