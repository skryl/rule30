import Rule30.TwoSixLog

/-!
Appending a letter replaces the terminator and restores a fresh
terminator immediately beyond it. Only six raw responses are used,
regardless of the program, register lengths or depth of history.
No previous symbol or header bit changes at the new observation.
-/
namespace Rule30.Two.Six.Log
open Ray.Field (Board Calibrated)
open Ruler (frame)
open Transit.Front (sample)

def target (d : Nat) (j : Nat) := if j<3 then d.testBit j else true

def rounds (s : Board) (i d : Nat) :=
  Transit.Front.find s.row 1 s.tap i 0 (target d) 6

def delay (s : Board) (o d : Nat) :=
  let i := address o (limit s o)
  2^i*rounds s i d

def write (s : Board) (o d : Nat) := s.after (delay s o d)

variable {s : Board} {o i d j : Nat} {w : List Nat}

theorem after_zero (s : Board) : s.after 0=s := by simp [Board.after,Ruler.origin]

theorem after_add (s : Board) (a b : Nat) : (s.after a).after b=s.after (a+b) := by
  simp [Board.after,Ruler.add];omega

theorem probe (h : Calibrated s) (k : Nat) :
    (s.after (2^i*k)).read (i+j)=sample s.row 1 s.tap i 0 k j := by
  rw [Board.read,h.stable,sample,Nat.one_mul,Nat.zero_add];rfl

theorem responses (h : Calibrated s) (i d : Nat) :
    rounds s i d<64 ∧
      ∀ j<6, (s.after (2^i*rounds s i d)).read (i+j)=target d j := by
  obtain ⟨l,g⟩ := h.rays.finds i 0 6 (target d)
  exact ⟨l,fun j a => (probe h _).trans (g j a)⟩

theorem earliest (h : Calibrated s) {k : Nat}
    (g : ∀ j<6, (s.after (2^i*k)).read (i+j)=target d j) : rounds s i d≤k := by
  by_cases p : k<64
  · have q : rounds s i d=k := h.rays.unique (n:=6) (t:=0) (i:=i) p
      (fun j l => (probe (j:=j) h k).symm.trans (g j l))
    exact Nat.le_of_eq q
  exact Nat.le_trans (Nat.le_of_lt (responses h i d).1) (by omega)

theorem keep (h : Calibrated s) (a : j<i) (k : Nat) :
    (s.after (2^i*k)).read j=s.read j := by
  have e := h.rays.right i 0 k (h.rays.earlier a)
  rw [Nat.one_mul,Nat.zero_add,Ruler.origin] at e
  rw [Board.read,h.stable]
  exact e

theorem Holds.kept (h : Holds s o w) (d : Nat) (a : j<address o w.length) :
    (write s o d).read j=s.read j := by
  rw [write,delay,h.limit];exact keep h.good a _

theorem Holds.previous (h : Holds s o w) (d : Nat) (a : j<w.length) :
    cell (write s o d) o j=cell s o j := by
  rw [cell,cell]
  rw [h.kept d (by unfold address;omega),h.kept d (by unfold address;omega),
    h.kept d (by unfold address;omega)]

theorem Holds.written (h : Holds s o w) (l : d<7) :
    cell (write s o d) o w.length=d ∧ cell (write s o d) o (w.length+1)=7 := by
  let i := address o w.length
  have e (j : Nat) (a : j<6) : (write s o d).read (i+j)=target d j := by
    rw [write,delay,h.limit]
    exact (responses h.good i d).2 _ a
  have g : address o (w.length+1)=i+3 := by unfold i address;omega
  constructor
  · change triple ((write s o d).read (i+0)) ((write s o d).read (i+1))
      ((write s o d).read (i+2))=d
    rw [e _ (by decide),e _ (by decide),e _ (by decide)]
    exact decode d (by omega)
  rw [cell,g]
  change triple ((write s o d).read (i+3)) ((write s o d).read (i+4))
    ((write s o d).read (i+5))=7
  rw [e _ (by decide),e _ (by decide),e _ (by decide)];rfl

theorem Holds.cost (h : Holds s o w) (l : d<7) :
    0<delay s o d ∧ delay s o d<64*2^(address o w.length) := by
  constructor
  · by_cases e : delay s o d=0
    · have a := (h.written l).1
      rw [write,e,after_zero,h.endAt] at a
      omega
    omega
  rw [delay,h.limit,Nat.mul_comm 64]
  exact Nat.mul_lt_mul_of_pos_left (responses h.good _ _).1 (Nat.two_pow_pos _)

theorem Holds.write (h : Holds s o w) (l : d<7) : Holds (Log.write s o d) o (w++[d]) := by
  refine ⟨h.good.after _,?_,?_,?_⟩
  · intro v a
    rcases List.mem_append.mp a with e|e
    · exact h.symbols v e
    rw [List.mem_singleton.mp e];exact l
  · intro j a
    by_cases b : j<w.length
    · rw [h.previous _ b,h.word _ b,List.getElem_append_left b]
    have c : j=w.length := by simp only [List.length_append,List.length_cons,List.length_nil] at a;omega
    subst j
    rw [List.getElem_append_right (by omega)]
    simpa only [Nat.sub_self,List.getElem_cons_zero] using (h.written l).1
  rw [List.length_append,List.length_cons,List.length_nil]
  exact (h.written l).2

end Rule30.Two.Six.Log
