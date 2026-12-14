import Rule30.RecurrentWindow

/-!
Eight possible pairs of commands. Each contains the independent
low and high data bits and the second-visit selector at fixed sites.
Both visits have the same two right-moving addresses. As a diagnostic
one can flip the first selector, the first low or high write, or the
second low write. Every case returns a complete 102-cell packet.
-/
namespace Rule30.Recurrent.Dual
open Rule30.Packet Plan.Packed Routing Routing.Op Stride Line

local instance : Inhabited Words := ⟨⟨0,0,0,0⟩⟩

abbrev Command := Bool × Bool × Bool

def serial (p : Command) := index p.1 p.2.1 p.2.2

def pack (p : Command) : Words :=
  [⟨436991,10,503610,10⟩,
   ⟨336633,11,301710,10⟩,
   ⟨455610,10,172341,10⟩,
   ⟨352513,10,407366,11⟩,
   ⟨438213,10,349963,10⟩,
   ⟨337730,11,100024,10⟩,
   ⟨456608,10,454840,10⟩,
   ⟨353537,10,285901,12⟩][serial p]!

def offset (p : Command) : Phase := [4,2,2,6,5,7,1,0][serial p]!

def data (p : Command) := (p.1,p.2.1)
def select (p : Command) := p.2.2
def invert (v : Bool × Bool) (s : Bool) := (v.1 ^^ !s,v.2 ^^ s)
def write1 (p : Command) (g : Bool) := invert (data p) g
def write2 (p : Command) (g : Bool) := invert (write1 p g) (select p)

def low (u v : Bool) := u && !v
def high (u v : Bool) := !u && v
def last (u v : Bool) := u && v

def transmit (p : Command) (g e u v : Bool) :=
  (write2 p (g ^^ e)).1 ^^ low u v ^^ last u v

def instructions (p : Command) (y : Row) := (pack p).load (align (offset p) y)

def Setup (x y : Row) (p : Command) (g : Bool) :=
  At x (instructions p y) (signal g)

def sends (x : Row) (e u v : Bool) :=
  frame (complete x e (low u v) (high u v) (last u v)) 48

private theorem q0 : (Op.mk 13 19 436991 10).Safe := by constructor <;> decide +kernel
private theorem r0 : (Op.mk 13 19 503610 10).Safe := by constructor <;> decide +kernel
private theorem q1 : (Op.mk 13 19 336633 11).Safe := by constructor <;> decide +kernel
private theorem r1 : (Op.mk 13 19 301710 10).Safe := by constructor <;> decide +kernel
private theorem q2 : (Op.mk 13 19 455610 10).Safe := by constructor <;> decide +kernel
private theorem r2 : (Op.mk 13 19 172341 10).Safe := by constructor <;> decide +kernel
private theorem q3 : (Op.mk 13 19 352513 10).Safe := by constructor <;> decide +kernel
private theorem r3 : (Op.mk 13 19 407366 11).Safe := by constructor <;> decide +kernel
private theorem q4 : (Op.mk 13 19 438213 10).Safe := by constructor <;> decide +kernel
private theorem r4 : (Op.mk 13 19 349963 10).Safe := by constructor <;> decide +kernel
private theorem q5 : (Op.mk 13 19 337730 11).Safe := by constructor <;> decide +kernel
private theorem r5 : (Op.mk 13 19 100024 10).Safe := by constructor <;> decide +kernel
private theorem q6 : (Op.mk 13 19 456608 10).Safe := by constructor <;> decide +kernel
private theorem r6 : (Op.mk 13 19 454840 10).Safe := by constructor <;> decide +kernel
private theorem q7 : (Op.mk 13 19 353537 10).Safe := by constructor <;> decide +kernel
private theorem r7 : (Op.mk 13 19 285901 12).Safe := by constructor <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem valid (p : Command) : (pack p).Valid := by
  obtain ⟨a,b,c⟩ := p
  cases a <;> cases b <;> cases c
  · exact ⟨q0,r0⟩
  · exact ⟨q1,r1⟩
  · exact ⟨q2,r2⟩
  · exact ⟨q3,r3⟩
  · exact ⟨q4,r4⟩
  · exact ⟨q5,r5⟩
  · exact ⟨q6,r6⟩
  · exact ⟨q7,r7⟩

private theorem sites (p : Command) :
    (pack p).q.testBit 10 = p.1 ∧ (pack p).q.testBit 14 = p.2.1 ∧
      (pack p).q.testBit 16 = p.2.2 := by
  obtain ⟨a,b,c⟩ := p
  decide +revert +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem correct (p : Command) (g e : Bool) : checked (pack p) g e = true := by
  obtain ⟨a,b,c⟩ := p
  decide +revert +kernel

private def triple (z i : Nat) := (z.testBit i,z.testBit (i+1),z.testBit (i+2))

set_option maxRecDepth 6000 in
private theorem pair_ok (p : Command) (g e : Bool) :
    let z := atFirst (pack p) g e
    let r := write1 p (g ^^ e)
    triple z 903 = (r.1,!(select p),false) ∧
    triple z 907 = (r.2,select p,false) := by
  obtain ⟨a,b,c⟩ := p
  dsimp only
  decide +revert +kernel

variable {x y : Row} {p : Command} {g : Bool}

theorem Setup.fields (r : Setup x y p g) :
    x (-9) = p.1 ∧ x (-5) = p.2.1 ∧ x (-3) = select p := by
  have h := Words.present (valid p) r
  have a := sites p
  rw [h 10 (by decide),h 14 (by decide),h 16 (by decide)] at a
  exact a

theorem Setup.firstWrite (r : Setup x y p g) (e : Bool) :
    read (seen x e) 49 = ((write1 p (g ^^ e)).1,!(select p),false) ∧
    read (seen x e) 53 = ((write1 p (g ^^ e)).2,select p,false) := by
  have h := window (valid p) r (correct p g e)
  have a := pair_ok p g e
  have n : 910 ≤ n3 g := by cases g <;> decide
  simp only [triple,h 903 (by omega),h 904 (by omega),h 905 (by omega),h 907 (by omega),
    h 908 (by omega),h 909 (by omega)] at a
  exact a

theorem Setup.secondWrite (r : Setup x y p g) (e h k f : Bool) :
    (passed x e h k f 50, passed x e h k f 54) =
      ((write2 p (g ^^ e)).1 ^^ h ^^ f, (write2 p (g ^^ e)).2 ^^ k) := by
  have a := r.firstWrite e
  simp only [read,Prod.mk.injEq] at a
  change (seen x e 49 = _ ∧ seen x e 50 = _ ∧ seen x e 51 = _) ∧
    (seen x e 53 = _ ∧ seen x e 54 = _ ∧ seen x e 55 = _) at a
  have u (z : Row) (b : Bool) (s : Int) : mark z s b s = (z s ^^ b) := by
    cases b <;> simp [mark,toggle]
  have no (z : Row) (b : Bool) (s t : Int) (ne : s ≠ t) : mark z s b t = z t := by
    cases b <;> simp [mark,toggle,Ne.symm ne]
  have swap (x y z : Bool) : (x ^^ y ^^ z) = (x ^^ z ^^ y) := by decide +revert +kernel
  rw [passed,u,no _ _ _ _ (by decide)]
  change ((localRule (changedPair x e h k 49) (changedPair x e h k 50)
      (changedPair x e h k 51) ^^ f),
    localRule (changedPair x e h k 53) (changedPair x e h k 54)
      (changedPair x e h k 55)) = _
  simp only [changedPair,no _ _ 53 49 (by decide),no _ _ 53 50 (by decide),
    no _ _ 53 51 (by decide),no _ _ 53 54 (by decide),no _ _ 53 55 (by decide),
    no _ _ 49 50 (by decide),no _ _ 49 51 (by decide),no _ _ 49 53 (by decide),
    no _ _ 49 54 (by decide),no _ _ 49 55 (by decide),u,a.1.1,a.1.2.1,a.1.2.2,
    a.2.1,a.2.2.1,a.2.2.2,localRule,Bool.or_false,write2,invert]
  rw [swap _ h,swap _ k]

end Rule30.Recurrent.Dual
