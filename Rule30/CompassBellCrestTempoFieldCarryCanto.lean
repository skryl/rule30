import Rule30.CompassBellCrestTempoFieldCarryAltoDecision

/-! Two single interventions at a stationary high-high contact. The low strip can retain its last cell whenever that cell masks the unknown eastern input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Fir (view)
open Alto (beat stamp origin window)


open Acorn (Reads)

def nextWidth (w z : Nat) := if z.testBit (w-1) then w else w-1
def press (x : Row) (i : Nat) (e : Bool) := if e then Mast.flip x i else x
def tapWord (z i : Nat) (e : Bool) := if e then z ^^^ 2^i else z
def rest (x : Row) (e f : Bool) := press (Rule30.step (press x 2 e)) 0 f
def source (e f : Bool) :=
  tapWord (Acorn.packed (Mast.clock 3) (tapWord (Mast.fixed true 3) 2 e)) 0 f

variable {x : Row} {w z p t : Nat}

theorem keep (h : Reads x w z) :
    Reads (Rule30.step x) (nextWidth w z) (Acorn.packed (x (-1)) z) := by
  intro i l
  by_cases g : i+1<w
  · exact (show Reads x (i+1+1) z from fun j a => h j (by omega)).next i (by omega)
  have a : i<w ∧ z.testBit i=true := by
    unfold nextWidth at l
    split at l
    · rename_i b
      exact ⟨l,by rw [show i=w-1 by omega,b]⟩
    omega
  rw [Acorn.packed,Nat.shiftRight_eq_div_pow,show (2:Nat)^1=2 by decide]
  change Rule30.step x i=(Center.driven z (x (-1))).testBit i
  rw [Rule30.step,Center.driven_bit,h _ a.1,a.2]
  by_cases b : i=0
  · rw [if_pos b,b];rfl
  rw [if_neg b,show (↑i:Int)-1=↑(i-1) by omega,h _ (by omega)]
  simp [localRule]

theorem reading (h : Reads x w z) (j : Nat) (e : Bool) :
    Reads (press x j e) w (tapWord z j e) := by
  cases e
  · exact h
  intro i l
  rw [press,tapWord,if_pos rfl,if_pos rfl,Mast.flip,h i l,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases g : i=j
  · simp [g]
  simp [g,Ne.symm g];omega

theorem west (h : Mast.West x p) (j : Nat) (e : Bool) : Mast.West (press x j e) p := by
  cases e
  · exact h
  intro i
  rw [press,if_pos rfl,Mast.flip,if_neg (by omega),h]

theorem field (h : Mast.State true x 3) : Reads x 26 (Mast.fixed true 3) := by
  have e := h.2
  simp only [Mast.member,Bool.and_eq_true,beq_iff_eq] at e
  intro i l
  have q := congrArg (fun w : Nat => w.testBit i) e.1
  dsimp only at q
  rw [Nat.testBit_mod_two_pow,decide_eq_true (show i<Mast.base true from l),
    Bool.true_and,Center.word_bit _ _ (show i<Mast.width true from Nat.lt_of_lt_of_le l (by decide)),
    Int.zero_add] at q
  exact q

theorem start (h : Mast.State true x 3) (e f : Bool) :
    Mast.West (rest x e f) 4 ∧ Reads (rest x e f) 25 (source e f) := by
  have g := west h.1 2 e
  have u := reading (field h) 2 e
  have r := u.next
  rw [g.pin] at r
  exact ⟨west (g.next (by decide) rfl) 0 f,reading r 0 f⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
