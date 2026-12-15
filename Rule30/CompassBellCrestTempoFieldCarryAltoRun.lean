import Rule30.CompassBellCrestTempoFieldCarryAlto

/-! A ninety-tick finite certificate fixes the state forever and the last phase error at site two. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)
open Fir (view)
open Lilt (pulse)


def phase (t : Nat) := (8+t)%14
def sim (a : Bool) : Nat → Nat
  | 0 => joined a
  | t+1 => Acorn.packed (Mast.clock (phase t)) (sim a t)

def beat (a : Bool) (p : Nat) := (Mast.fixed a p).testBit 2

set_option maxHeartbeats 3000000 in
theorem ready (a : Bool) : (∀t : Fin 90,
    (Mast.clock (phase t.val) || (sim a t.val).testBit 0)=
      (Mast.clock (phase t.val) || Mast.shield (phase t.val))) ∧
    Mast.member a 0 (sim a 90%2^Mast.width a)=true ∧
    (∀t : Fin 90,54<t.val → (sim a t.val).testBit 2=beat a (phase t.val)) ∧
    (sim a 54).testBit 2≠(sim a 68).testBit 2 := by
  cases a <;> decide +kernel

variable {x : Row} {a : Bool} {t p : Nat}

theorem Entry.advance (h : Entry x a) (l : t≤90) :
    Mast.West (run x t) (phase t) ∧ Acorn.Reads (run x t) (281-t) (sim a t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    obtain ⟨g,b⟩ := ih (by omega)
    have c := (ready a).1 ⟨t,by omega⟩
    dsimp only at c
    rw [←b 0 (by omega),Int.natCast_zero] at c
    rw [show 281-t=281-(t+1)+1 by omega] at b
    rw [run,sim,←g.pin,show phase (t+1)=(phase t+1)%14 by unfold phase;omega]
    exact ⟨g.next (by unfold phase;omega) c,b.next⟩

theorem Entry.hold (h : Entry x a) : Mast.State a (run x 90) 0 := by
  obtain ⟨g,b⟩ := h.advance (t:=90) (by decide)
  have c : Acorn.Reads (run x 90) (Mast.width a) (sim a 90) :=
    fun i l => b _ (Nat.lt_of_lt_of_le l (by cases a <;> decide))
  refine ⟨g,?_⟩
  rw [c.value]
  exact (ready _).2.1

theorem fixed (h : Mast.State a x p) (i : Nat) (l : i<8) :
    x i=(Mast.fixed a p).testBit i := by
  have e := h.2
  simp only [Mast.member,Bool.and_eq_true,beq_iff_eq] at e
  have q := congrArg (fun w : Nat => w.testBit i) e.1
  dsimp only at q
  rw [Nat.testBit_mod_two_pow,decide_eq_true (show i<Mast.base a by cases a <;> unfold Mast.base <;> split <;> omega),
    Bool.true_and,Center.word_bit _ _ (show i<Mast.width a by cases a <;> unfold Mast.width <;> split <;> omega),
    Int.zero_add] at q
  exact q

theorem Entry.steady (h : Entry x a) (l : 90≤t) :
    Mast.State a (run x t) (phase t) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [run_add,show phase (90+k)=k%14 by unfold phase;omega]
  exact h.hold.after _

theorem Entry.stable (h : Entry x a) (l : 54<t) : run x t 2=beat a (phase t) := by
  by_cases q : t<90
  · exact ((h.advance (t:=t) (by omega)).2 2 (by omega)).trans ((ready a).2.2.1 ⟨t,q⟩ l)
  exact fixed (h.steady (by omega)) 2 (by decide)

theorem Entry.last (h : Entry x a) : run x 54 2≠run x 68 2 := by
  have b : run x 54 2=(sim a 54).testBit 2 := (h.advance (by decide)).2 2 (by decide)
  have c : run x 68 2=(sim a 68).testBit 2 := (h.advance (by decide)).2 2 (by decide)
  rw [b,c]
  exact (ready _).2.2.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
