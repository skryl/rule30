import Rule30.CompassBellCrestTempoRelease

/-! Nine ordinary ticks compute NAND on a literal at j−1 and the
generated cadence bit at j+8. The output at j+1 is already a new
cadence bit. All three sites belong to ordinary Rule 30 cells. -/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Gate
open Restart (under realized)
open Turn (Present path pathStep)

def word (s : Bool) := (Phase.start s).word
def packet (b : Bool) := if b then 49295 else 16527
def tone (t : Nat) := (0x33363 >>> (2*t)) % 4
def input (s b : Bool) := (26,2^16*word s+packet b)
def nand (s b : Bool) := !(s && b)

def paint (j : Int) (b : Bool) (y : Row) : Row := fun i =>
  if i<j-16 then under tone (j-7) 9 y i else (packet b).testBit (i-(j-16)).toNat

def Prepared (x : Row) (j : Int) (s b : Bool) (y : Row) :=
  Strip x j 10 (word s) ∧ ∀i<j,x i=paint j b y i

set_option maxHeartbeats 5000000 in
theorem checked (s b : Bool) :
    packet b < 2^16 ∧
    (∀t : Fin 9,2≤(path (input s b) t.val).1 ∧
      (path (input s b) t.val).2%4=tone t.val) ∧
    10≤(path (input s b) 9).1 ∧
      (path (input s b) 9).2%1024=word (nand s b) := by
  cases s <;> cases b <;> decide +kernel

variable {x y : Row} {j : Int} {s b : Bool}

theorem Prepared.path (p : Prepared x j s b y) (t : Nat) :
    Present x (j-16) t (path (input s b) t) := by
  apply pathStep
  rw [Present,Ruler.origin]
  have h : Strip x (j-16) 16 (packet b) := by
    intro i hi
    rw [p.2 _ (by omega),paint,if_neg (by omega),show (j-16+↑i-(j-16)).toNat=i by omega]
  exact Pace.join (l:=16) h p.1 (checked s b).1

theorem Prepared.next (p : Prepared x j s b y) :
    Strip (run x 9) (j-7) 10 (word (nand s b)) ∧ ∀ i<j-7,run x 9 i=y i := by
  have z := (checked s b).2
  constructor
  · have g := p.path 9
    rw [Present] at g
    have h := g.trim (m:=10) (q:=word (nand s b)) z.2.1 z.2.2
    intro i hi
    have r := h i hi
    rwa [Ruler.frame,show j-16+↑i+↑(9:Nat)=j-7+↑i by omega] at r
  apply realized (t:=0) (d:=9) (c:=tone)
  · intro i hi
    rw [run,p.2 _ (by omega),paint,if_pos (by omega)]
  intro t ht
  rw [Nat.zero_add,show j-7-↑(9:Nat)-↑(0:Nat)=j-16 by omega]
  obtain ⟨u,v⟩ := z.1 ⟨t,ht⟩
  have g := p.path t
  rw [Present] at g
  exact g.trim u v

theorem signal (p : Strip x j 10 (word s)) : x (j+8)=s :=
  (p 8 (by decide)).trans (by cases s <;> rfl)

theorem Prepared.literal (p : Prepared x j s b y) : x (j-1)=b := by
  rw [p.2 _ (by omega),paint,if_neg (by omega),show (j-1-(j-16)).toNat=15 by omega]
  cases b <;> rfl

theorem Prepared.raw (p : Prepared x j s b y) :
    run x 9 (j+1)=(!(x (j+8) && x (j-1))) := by
  rw [signal p.1,p.literal,show j+1=j-7+8 by omega]
  exact signal p.next.1

theorem Prepared.control (p : Prepared x j s b y) :
    Prepared (Five.Stock.flip x (j+8)) j (!s) b y := by
  constructor
  · intro i hi
    rw [Five.Stock.flip,p.1 i hi]
    simp only [show (j+↑i=j+8)=(i=8) by apply propext;omega]
    have a : ∀i : Fin 10,(if i.val=8 then !(word s).testBit i.val else (word s).testBit i.val)=
        (word (!s)).testBit i.val := by cases s <;> decide
    exact a ⟨i,hi⟩
  intro i hi
  rw [Five.Stock.flip,if_neg (by omega),p.2 _ hi]

theorem Prepared.command (p : Prepared x j s b y) :
    Prepared (Five.Stock.flip x (j-1)) j s (!b) y := by
  constructor
  · intro i hi
    rw [Five.Stock.flip,if_neg (by omega),p.1 i hi]
  intro i hi
  rw [Five.Stock.flip,p.2 _ hi,paint,paint]
  by_cases a : i<j-16
  · rw [if_pos a,if_pos a,if_neg (by omega)]
  rw [if_neg a,if_neg a]
  have g : ∀i : Fin 16,(if i.val=15 then !(packet b).testBit i.val else (packet b).testBit i.val)=
        (packet (!b)).testBit i.val := by cases b <;> decide
  simp only [show (i=j-1)=((i-(j-16)).toNat=15) by apply propext;omega]
  exact g ⟨(i-(j-16)).toNat,by omega⟩

theorem Prepared.uses (p : Prepared x j s b y) :
    (run x 9 (j+1) ≠ run (Five.Stock.flip x (j-1)) 9 (j+1)) ↔ x (j+8)=true := by
  rw [p.raw,p.command.raw,p.literal,p.command.literal,signal p.1,signal p.command.1]
  cases s <;> cases b <;> decide

end Rule30.HiddenTile.Difference.Pivot.Tempo.Gate
