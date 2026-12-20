import Rule30.LampStopQuintWakeMeetContact

/-!
A full-adder stage with an autonomous incoming carry. The two
new operand bits select one of three masks, independently of
that carry. The mask meets the moving pair. At tick 92 the raw
site +40 holds the sum. Both outgoing paths return the very
same pair interface 360 sites west of the contact point.
-/
namespace Rule30.LampStop.Quint.Wake.Ripple
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 22000

abbrev Digit := Bool × Bool

def sum (c : Bool) (p : Digit) := c ^^ p.1 ^^ p.2
def nextBit (c : Bool) (p : Digit) :=
  (p.1 && p.2) || (c && p.1) || (c && p.2)

theorem arithmetic (c : Bool) (p : Digit) :
    c.toNat+p.1.toNat+p.2.toNat=(sum c p).toNat+2*(nextBit c p).toNat := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> cases c <;> decide

def mask (p : Digit) : Nat :=
  if p.1=p.2 then (if p.1 then 0x308 else 0x80000048) else 0

def wordIn (p : Digit) (c : Bool) :=
  add (mark true c) ^^^ (mask p <<< 1)

def plate (p : Digit) : Row := fun j =>
  if j< -60 then stock 0 j else (wordIn p false).testBit (j+60).toNat

def entry (x : Row) (p : Digit) : Row := Meet.plan x 1260 (plate p)
def ticks (p : Digit) : Nat := if p.1=p.2 then 2160 else 2340

variable {x : Row} {c : Bool}

private theorem common (p : Digit) (c : Bool) (k : Nat) (l : k<65) :
    (wordIn p false).testBit k=(wordIn p c).testBit k := by
  have z : ∀u,∀k : Fin 65,(add (mark true false)).testBit k.val=
      (add (mark true u)).testBit k.val := by decide +kernel
  simp only [wordIn,Nat.testBit_xor,z c ⟨k,l⟩]

private theorem far (p : Digit) (c : Bool) (k : Nat) (l : 65≤k) :
    (wordIn p c).testBit k=(mark true c).testBit (k-60) := by
  have q : mask p <<< 1 < 2^65 := by
    obtain ⟨a,b⟩ := p
    cases a <;> cases b <;> decide
  have w : (mask p <<< 1).testBit k=false := by
    conv => lhs;lhs;rw [←Nat.mod_eq_of_lt q]
    rw [Nat.testBit_mod_two_pow,decide_eq_false (by omega)]
    rfl
  rw [wordIn,Nat.testBit_xor,w,Bool.xor_false,add_bits,if_neg (by omega)]

theorem contact (h : Pair x 420 true c) (p : Digit) :
    Patch (run (entry x p) 1260) (-60) (60+span true c) (wordIn p c) := by
  have a : Pair x (Meet.start 6) true c := h
  have b : Pair (run x 1260) 0 true c := by
    have e := h.visit 14
    simpa using e
  rw [entry,show (1260:Nat)=Meet.date 6 by rfl,Meet.separate a]
  constructor
  · intro k i l
    dsimp only
    rw [if_pos (by omega),plate,if_pos (by omega),stock]
    congr 1
    omega
  intro k l
  dsimp only
  by_cases f : k<65
  · rw [if_pos (by omega),plate,if_neg (by omega),
      show (-60+↑k+60:Int).toNat=k by omega,common p c k f]
  rw [if_neg (by omega),far _ _ _ (by omega),
    show (-60+↑k:Int)=0+↑(k-60:Nat) by omega]
  exact b.2 _ (by omega)

private theorem raw (p : Digit) (c : Bool) :
    (layer (wordIn p c) 92).testBit 8=sum c p := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem answer (h : Pair x 420 true c) (p : Digit) :
    run (entry x p) 1352 40=sum c p := by
  have a := (contact h p).2
  have s : 133≤span true c := by cases c <;> decide
  rw [show 1352=1260+92 by rfl,run_add,show (40:Int)= -60+↑(100:Nat) by omega,
    a.read (t:=92) (d:=100) (by decide) (by omega)]
  exact raw p c

private theorem reset (d c : Bool) :
    travel (span true d) (mark true d) 10 (60+span true c) (wordIn (d,d) c)=true := by
  cases d <;> cases c <;> decide +kernel

private theorem unchanged {p : Digit} (z : p.1≠p.2)
    (a : Patch x (-60) (60+span true c) (wordIn p c)) :
    Pair (run x 1080) (-360) true (nextBit c p) := by
  have q : wordIn p c=add (mark true c) := by simp [wordIn,mask,z]
  rw [q] at a
  have g : Pair x 0 true c := Meet.rise (j:= -60) (n:=span true c) (w:=mark true c) a
  have e := g.visit 12
  have d : nextBit c p=c := (by decide : ∀a b c,a≠b → nextBit c (a,b)=c) p.1 p.2 c z
  rw [d]
  rw [show (0:Int)-30*↑(12:Nat)= -360 by rfl,show (12%2==1)=false by rfl,Bool.xor_false] at e
  exact e

theorem leaves (h : Pair x 420 true c) (p : Digit) :
    Pair (run (entry x p) (ticks p)) (-360) true (nextBit c p) := by
  have a := contact h p
  obtain ⟨u,v⟩ := p
  by_cases z : u=v
  · subst v
    have q := a.travel (reset u c)
    rw [show 90*10=900 by rfl,show -60-(30:Int)*↑(10:Nat)= -360 by rfl,←run_add] at q
    rw [show nextBit c (u,u)=u by cases c <;> cases u <;> decide]
    rw [show ticks (u,u)=1260+900 by simp [ticks]]
    exact q
  rw [show ticks (u,v)=1260+1080 by simp [ticks,z],run_add]
  exact unchanged z a

end Rule30.LampStop.Quint.Wake.Ripple
