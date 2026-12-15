import Rule30.TwoSixValveSelector

/-!
All five arithmetic modes on the same moving 17-cell header.
Each result bit is a physical measurement at moving coordinate −2.
The requested packets use only copies of the input bits or their
complements. No arithmetic output, division or remainder enters a
packet. The last measurement always supplies bit zero.
-/
namespace Rule30.Two.Six.Valve.ALU
open Ray.Field (Board Calibrated)
open Packet (evolve)

structure Wire where
  source : Nat
  delay : Nat

structure Lines where
  lo : Wire
  mi : Wire
  hi : Wire

def splice (d e : Nat) := Log.triple (d.testBit 0) (e.testBit 1) (e.testBit 2)

def copy (d : Nat) : Lines := ⟨⟨d,316⟩,⟨d,52⟩,⟨d,9⟩⟩
def rotate (d : Nat) : Lines := ⟨⟨d,105⟩,⟨d,24⟩,⟨d,65⟩⟩
def parts (d e : Nat) : Lines := ⟨⟨d,314⟩,⟨e,24⟩,⟨e,20⟩⟩

def route (mode : Mode) (a b c : Nat) :=
  match mode with
  | .stay => copy b
  | .twice => parts a b
  | .triple => rotate (splice b a)
  | .half => rotate (splice c b)
  | .third => parts b c

def Wire.value (w : Wire) := (evolve (code w.source false) w.delay).testBit 0
def Lines.value (v : Lines) := Log.triple v.lo.value v.mi.value v.hi.value

private theorem table : ∀ i : Fin 6,
    (copy i.val).value=i.val ∧ (rotate i.val).value=i.val/2+3*(i.val%2) ∧
    (Wire.mk i.val 314).value=(i.val/3).testBit 0 ∧
    (Wire.mk i.val 24).value=(i.val%3).testBit 0 ∧
    (Wire.mk i.val 20).value=(i.val%3).testBit 1 := by decide +kernel

private theorem join : ∀ i j : Fin 6,
    splice i.val j.val<6 ∧ splice i.val j.val/2=j.val/2 ∧ splice i.val j.val%2=i.val%2 ∧
    Log.triple ((i.val/3).testBit 0) ((j.val%3).testBit 0) ((j.val%3).testBit 1)=
      2*(j.val%3)+i.val/3 := by decide +kernel

variable {a b c d e : Nat}

theorem combine (u : d<6) (v : e<6) : (parts d e).value=2*(e%3)+d/3 := by
  obtain ⟨_,_,l,_⟩ := table ⟨d,u⟩
  obtain ⟨_,_,_,m,h⟩ := table ⟨e,v⟩
  change (Wire.mk d 314).value=(d/3).testBit 0 at l
  change (Wire.mk e 24).value=(e%3).testBit 0 at m
  change (Wire.mk e 20).value=(e%3).testBit 1 at h
  simp only [Lines.value,parts,l,m,h]
  exact (join ⟨d,u⟩ ⟨e,v⟩).2.2.2

theorem paired (u : d<6) (v : e<6) :
    (rotate (splice d e)).value=e/2+3*(d%2) := by
  obtain ⟨g,l,h,_⟩ := join ⟨d,u⟩ ⟨e,v⟩
  have r := (table ⟨splice d e,g⟩).2.1
  simp only at r l h
  rw [r,l,h]

theorem arithmetic (mode : Mode) (u : a<6) (v : b<6) (w : c<6) :
    (route mode a b c).value=gate mode a b c := by
  cases mode with
  | stay => exact (table ⟨b,v⟩).1
  | twice => exact combine u v
  | triple => exact (paired v u).trans (Nat.add_comm ..)
  | half => exact paired w v
  | third => exact (combine v w).trans (Nat.add_comm ..)

def Lines.Valid (v : Lines) := v.lo.source<6 ∧ v.mi.source<6 ∧ v.hi.source<6

theorem valid (mode : Mode) (u : a<6) (v : b<6) (w : c<6) : (route mode a b c).Valid := by
  have p : splice b a<6 := (join ⟨b,v⟩ ⟨a,u⟩).1
  have q : splice c b<6 := (join ⟨c,w⟩ ⟨b,v⟩).1
  cases mode <;> simp only [Lines.Valid,route,copy,rotate,parts,u,v,w,p,q,and_self]

def Wire.time (w : Wire) (s : Board) := seek s w.source false+w.delay
def Wire.sample (w : Wire) (s : Board) := (s.after (w.time s)).row (-2)
def Lines.result (v : Lines) (s : Board) := Log.triple (v.lo.sample s) (v.mi.sample s) (v.hi.sample s)

variable {s : Board}

theorem measured (h : Calibrated s) (r : Head s) (w : Wire) (l : w.source<6) :
    w.sample s=w.value := by
  have a : Calibrated (arm s w.source false) := h.after _
  have g := encoded (a.after w.delay) 0
  rw [Int.natCast_zero,Int.add_zero,shifted a,packet r h l] at g
  rw [Wire.sample,Wire.time,←Log.after_add]
  exact g.symm

theorem computed (h : Calibrated s) (r : Head s) (mode : Mode)
    (u : a<6) (v : b<6) (w : c<6) : (route mode a b c).result s=gate mode a b c := by
  obtain ⟨l,m,t⟩ := valid mode u v w
  rw [Lines.result,measured h r _ l,measured h r _ m,measured h r _ t]
  exact arithmetic mode u v w

structure Timing (q : Lines) (s : Board) : Prop where
  middle : q.mi.time s<q.lo.time s
  high : q.hi.time s<q.lo.time s
  early : 77≤q.lo.time s
  late : q.lo.time s≤571

theorem timing (r : Head s) (mode : Mode) (u : a<6) (v : b<6) (w : c<6) :
    Timing (route mode a b c) s := by
  obtain ⟨l,m,t⟩ := valid mode u v w
  have x := (reached r l false).1
  have y := (reached r m false).1
  have z := (reached r t false).1
  cases mode <;> constructor <;> simp only [route,copy,rotate,parts,Wire.time] at x y z ⊢ <;> omega

end Rule30.Two.Six.Valve.ALU
