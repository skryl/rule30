import Rule30.CompassBellCrestTempoFieldCarryCanto

/-! Either single edit enters the permanently cold state by eighteen ticks. The three columns used for the paired contacts agree with cold from tick four. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Fir (view)
open Alto (beat stamp origin window)


def phase (t : Nat) := (4+t)%14
def sim (e f : Bool) : Nat → Nat
  | 0 => source e f
  | t+1 => Acorn.packed (Mast.clock (phase t)) (sim e f t)
def span (e f : Bool) : Nat → Nat
  | 0 => 25
  | t+1 => nextWidth (span e f t) (sim e f t)

theorem safe (e f : Bool) : ∀t : Fin 18,
    13≤span e f t.val ∧
    (Mast.clock (phase t.val) || (sim e f t.val).testBit 0)=
      (Mast.clock (phase t.val) || Mast.shield (phase t.val)) := by
  cases e <;> cases f <;> decide +kernel

theorem low (e : Bool) :
    Mast.member false 7 (sim e (!e) 17%2^13)=true ∧
    (∀t : Fin 18,3≤t.val →
      (sim e (!e) t.val).testBit 0=(Mast.fixed false (phase t.val)).testBit 0 ∧
      (sim e (!e) t.val).testBit 2=beat false (phase t.val)) := by
  cases e <;> decide +kernel

variable {x : Row} {p t : Nat} {b : Bool}

theorem advance (h : Mast.State true x 3) (e f : Bool) (l : t≤17) :
    Mast.West (run (rest x e f) t) (phase t) ∧
      Acorn.Reads (run (rest x e f) t) (span e f t) (sim e f t) := by
  induction t with
  | zero => exact start h e f
  | succ t ih =>
    obtain ⟨g,b⟩ := ih (by omega)
    obtain ⟨a,c⟩ := safe e f ⟨t,by omega⟩
    dsimp only at a c
    rw [←b 0 (by omega),Int.natCast_zero] at c
    rw [run,sim,span,←g.pin,show phase (t+1)=(phase t+1)%14 by unfold phase;omega]
    exact ⟨g.next (by unfold phase;omega) c,keep b⟩

theorem enters (h : Mast.State true x 3) (e : Bool) :
    Mast.State false (run (rest x e (!e)) 17) 7 := by
  obtain ⟨g,b⟩ := advance h e (!e) (t:=17) (by decide)
  have c : Acorn.Reads (run (rest x e (!e)) 17) (Mast.width false) (sim e (!e) 17) :=
    fun i l => b _ (Nat.lt_of_lt_of_le l (safe e (!e) ⟨17,by decide⟩).1)
  refine ⟨g,?_⟩
  rw [c.value]
  exact (low _).1

theorem forever (h : Mast.State b x p) (l : p<14) (t : Nat) :
    Mast.State b (run x t) ((p+t)%14) := by
  induction t with
  | zero => simpa only [Nat.add_zero,Nat.mod_eq_of_lt l] using h
  | succ t ih =>
    rw [run,show (p+(t+1))%14=((p+t)%14+1)%14 by omega]
    exact ih.next (by omega)

def Holds (x : Row) (p : Nat) :=
  Mast.West x p ∧ x 0=(Mast.fixed false p).testBit 0 ∧ x 2=beat false p

theorem holds (h : Mast.State true x 3) (e : Bool) (l : 3≤t) :
    Holds (run (rest x e (!e)) t) (phase t) := by
  by_cases a : t≤17
  · obtain ⟨p,q⟩ := advance h e (!e) a
    have g : 13≤span e (!e) t := (safe e (!e) ⟨t,by omega⟩).1
    obtain ⟨b,c⟩ := (low e).2 ⟨t,by omega⟩ l
    exact ⟨p,(q 0 (by omega)).trans b,(q 2 (by omega)).trans c⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 17≤t by omega)
  have g := forever (enters h e) (by decide) j
  rw [run_add,show phase (17+j)=(7+j)%14 by unfold phase;omega]
  exact ⟨g.1,Alto.fixed g 0 (by decide),Alto.fixed g 2 (by decide)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
