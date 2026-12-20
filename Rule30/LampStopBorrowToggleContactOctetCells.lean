import Rule30.LampStopBorrowToggleContactOctetFlip

/-!
The update on the raw five wires, independent of any symbolic
initial register. A certified timing source needs no assumption
on those wires to start the following step. Their eastern border
survives any changes confined to the five cells or their west.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 8700

structure Bits where
  key : Bool
  low : Bool
  mode : Bool
  mid : Bool
  high : Bool
deriving DecidableEq

def read (x : Row) (j : Int) : Bits :=
  ⟨x (j-193),x (j-194),x (j-195),x (j-196),x (j-197)⟩

def Bits.carry (s : Bits) :=
  if s.key && s.mode then s.low || s.mid
  else if s.key || s.mode then s.low || !s.mid
  else !s.low && !s.mid

def Bits.next (s : Bits) (final v : Bool) : Bits :=
  ⟨Stride.output s.key final v,s.low ^^ s.key,s.mode,
    s.mid ^^ (s.low ^^ (s.key && s.mode)),s.high ^^ s.carry⟩

def Bits.val (s : Bits) : Data :=
  ⟨(s.low.toNat+2*s.mid.toNat+4*s.high.toNat)%8,by omega⟩
def Bits.fold (w : Nat) : Bits :=
  ⟨w.testBit 4,w.testBit 3,w.testBit 2,w.testBit 1,w.testBit 0⟩

def Clocked (x : Row) (j : Int) (n : Nat) (v : Bool) :=
  ∃z b d q, Timing z j n v ∧ Has z (j-197) 53 (code b d q) ∧
    ∀r,j-192≤r → x r=frame z 42 r

private theorem packBits (s : Bits) :
    Bits.fold (output s.key s.mode s.val)=s := by
  obtain ⟨b,a,d,m,f⟩ := s
  exact (by decide +kernel : ∀b a d m f : Bool,
    let s : Bits := ⟨b,a,d,m,f⟩
    Bits.fold (output s.key s.mode s.val)=s) b a d m f

private theorem truth (s : Bits) (l v : Bool) :
    Bits.fold (output (Stride.output s.key l v) s.mode (advance s.key s.mode s.val))=
      s.next l v := by
  obtain ⟨b,a,d,m,f⟩ := s
  exact (by decide +kernel : ∀b a d m f l v : Bool,
    let s : Bits := ⟨b,a,d,m,f⟩
    Bits.fold (output (Stride.output b l v) d (advance b d s.val))=s.next l v) b a d m f l v

variable {x y : Row} {j : Int} {b d v : Bool} {q : Data} {n k : Nat}

theorem pattern (x : Row) (j : Int) (w : Nat) :
    Has x (j-197) 5 w ↔ Bits.fold w=read x j := by
  constructor
  · intro h
    have p := h 4 (by decide)
    have a := h 3 (by decide)
    have d := h 2 (by decide)
    have m := h 1 (by decide)
    have f := h 0 (by decide)
    rw [Bits.fold,p,a,d,m,f,read]
    congr 2 <;> omega
  intro h i l
  simp only [Bits.fold,read,Bits.mk.injEq] at h
  have g : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases g with rfl|rfl|rfl|rfl|rfl
  · rw [show j-197+↑(0:Nat)=j-197 by omega];exact h.2.2.2.2
  · rw [show j-197+↑(1:Nat)=j-196 by omega];exact h.2.2.2.1
  · rw [show j-197+↑(2:Nat)=j-195 by omega];exact h.2.2.1
  · rw [show j-197+↑(3:Nat)=j-194 by omega];exact h.2.1
  · rw [show j-197+↑(4:Nat)=j-193 by omega];exact h.1

theorem install (h : At x j (128*n) v) (p : Has (frame x 102) (j-197) 53 (code b d q)) :
    Clocked (frame x 144) j n v := by
  refine ⟨frame x 102,b,d,q,start h,p,?_⟩
  intro r _
  rw [←Ruler.add]

theorem Clocked.replace (h : Clocked x j n v) (u : ∀r,j-192≤r → y r=x r) :
    Clocked y j n v := by
  obtain ⟨z,b,d,q,t,p,e⟩ := h
  exact ⟨z,b,d,q,t,p,fun r l => (u r l).trans (e r l)⟩

theorem Clocked.stable (h : Clocked x j n v) (l : k≤n) :
    Clocked (frame x (12288*k)) j (n-k) v := by
  obtain ⟨z,b,d,q,t,p,e⟩ := h
  refine ⟨frame z (12288*k),b,d,runReg b d q k,t.later l,t.write p l,?_⟩
  intro r u
  rw [Ruler.same e _ _ u,←Ruler.add,←Ruler.add,Nat.add_comm 42]

theorem Clocked.step (h : Clocked x j n v) (l : 0<n) :
    read (frame x 12288) j=(read x j).next (decide (1=n)) v := by
  obtain ⟨z,b,d,q,t,p,e⟩ := h
  let s := read x j
  have w := (pattern x j (output s.key s.mode s.val)).mpr (packBits s)
  have a := (pattern _ _ _).mp (t.resume p l e w (k:=1) (by omega))
  exact a.symm.trans (truth s _ _)

theorem Clocked.flip (h : Clocked x j n v) (u : Slot) :
    Clocked (toggle x j u) j n v := by
  apply h.replace
  intro r e
  rw [toggle,HiddenTile.Relay.put,cell,if_neg (by omega)]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet
