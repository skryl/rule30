import Rule30.HiddenTileTurnRun

/-! A command reads a single cell with unrestricted eastern
continuation. The two switches have disjoint physical supports.
The entire western pin sequence is the same for all commands. -/
namespace Rule30.HiddenTile.Turn
open Pace
open Ruler (frame)
open Restart (under realized)
open Buffer (Signal)

def Pulse (x : Row) (j : Int) (b : Bool) (a : Command) :=
  Strip x (j-137) 137 (packet a) ∧ x j=b

def paint (j : Int) (a : Command) (y : Row) : Row := fun i =>
  if i<j-137 then under tone (j-59) 78 y i else (packet a).testBit (i-(j-137)).toNat

def Ready (x : Row) (j : Int) (b : Bool) (a : Command) (y : Row) :=
  x j=b ∧ ∀ i<j, x i=paint j a y i

variable {x y : Row} {j : Int} {b : Bool} {a : Command}

theorem Pulse.atZero (h : Pulse x j b a) : Present x (j-137) 0 (source a b) := by
  have q : Strip x j 1 b.toNat := by
    intro i hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,h.2]
    cases b <;> decide
  have u := join (l:=137) h.1 q (small a)
  unfold Present
  rw [Ruler.origin]
  exact u

theorem Pulse.path (h : Pulse x j b a) :
    (∀ t, t<69 → Strip (frame x t) (j-137) 2 (tone t)) ∧
    (tip (a.action b)).On (frame x 69) (j-137) := by
  have q := transfer h.atZero (checked a.keep a.flip b) rfl
  exact ⟨fun _ => q.1 _ (by omega),q.2⟩

theorem Pulse.signal (h : Pulse x j b a) :
    Signal (run x 69) (j-68) (a.action b) := by
  have u := Buffer.position (Turn.signal h.path.2)
  rwa [show j-137+↑(69:Nat)=j-68 by omega] at u

theorem Pulse.trace (h : Pulse x j b a) :
    (∀ t, t<78 → Strip (frame x t) (j-137) 2 (tone t)) ∧
    run x 78 (j-59)=a.action b := by
  have p := contact (Turn.signal h.path.2)
  constructor
  · intro t l
    by_cases f : t<69
    · exact h.path.1 _ f
    have q := p.1 (t-69) (by omega)
    rw [←Ruler.add,show 69+(t-69)=t by omega] at q
    rw [tone,if_neg f]
    exact q
  have q := p.2
  rw [←Ruler.add,frame,show j-137+↑(69+9:Nat)=j-59 by omega] at q
  exact q

theorem Ready.pulse (h : Ready x j b a y) : Pulse x j b a := by
  refine ⟨?_,h.1⟩
  intro i hi
  rw [h.2 _ (by omega),paint,if_neg (by omega),show (j-137+↑i-(j-137)).toNat=i by omega]

theorem Ready.next (h : Ready x j b a y) :
    run x 78 (j-59)=a.action b ∧ ∀ i<j-59, run x 78 i=y i := by
  refine ⟨h.pulse.trace.2,?_⟩
  apply realized (t:=0) (d:=78) (c:=tone)
  · intro i hi
    rw [run,h.2 _ (by omega),paint,if_pos (by omega)]
  intro t ht
  rw [Nat.zero_add,show j-59-↑(78:Nat)-↑(0:Nat)=j-137 by omega]
  exact h.pulse.trace.1 _ ht

theorem Ready.change (h : Ready x j b a y) (v : Bool) :
    Ready (Register.set x j v) j v a y := by
  constructor
  · simp [Register.set]
  intro i hi
  rw [Register.set,if_neg (by omega),h.2 _ hi]

theorem Ready.transparent (h : Ready x j b a y) (z : Row) :
    Ready (fun i => if i<j then x i else z i) j (z j) a y := by
  constructor
  · simp
  intro i hi
  dsimp only
  rw [if_pos hi,h.2 _ hi]

def keepMask : Nat := 0x18000000000000000000000000000000000
def flipMask : Nat := 0x356e000000000000000000000000000000

theorem switches : ∀ k f, ∀ i : Fin 137,
    ((packet ⟨!k,f⟩).testBit i.val=((packet ⟨k,f⟩).testBit i.val ^^ keepMask.testBit i.val)) ∧
    ((packet ⟨k,!f⟩).testBit i.val=((packet ⟨k,f⟩).testBit i.val ^^ flipMask.testBit i.val)) ∧
    (keepMask.testBit i.val=true ↔ 135≤i.val) ∧
    (flipMask.testBit i.val=true → 121≤i.val ∧ i.val≤133) := by decide +kernel

theorem independent (j : Int) (y : Row) (a d : Command) (i : Int) (l : i<j-16) :
    paint j a y i=paint j d y i := by
  unfold paint
  split
  · rfl
  rename_i h
  let n : Fin 137 := ⟨(i-(j-137)).toNat,by omega⟩
  have g := switches false false n
  have e : keepMask.testBit n.val=false := Bool.eq_false_iff.mpr (fun q => by
    have := g.2.2.1.mp q;dsimp only [n] at this;omega)
  have f : flipMask.testBit n.val=false := Bool.eq_false_iff.mpr (fun q => by
    have := g.2.2.2 q;dsimp only [n] at this;omega)
  have fixed (c : Command) : (packet c).testBit n.val=(packet ⟨false,false⟩).testBit n.val := by
    obtain ⟨k,v⟩ := c
    cases k <;> cases v
    · rfl
    · simpa only [Bool.not_false,f,Bool.xor_false] using g.2.1
    · simpa only [Bool.not_false,e,Bool.xor_false] using g.1
    exact (show (packet ⟨true,true⟩).testBit n.val=(packet ⟨true,false⟩).testBit n.val by
      simpa only [Bool.not_false,f,Bool.xor_false] using (switches true false n).2.1).trans
      (by simpa only [Bool.not_false,e,Bool.xor_false] using g.1)
  exact (fixed a).trans (fixed d).symm

end Rule30.HiddenTile.Turn
