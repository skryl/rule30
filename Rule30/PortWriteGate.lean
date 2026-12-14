import Rule30.PortWritePacked

/-!
A recurring gate on three physical cells. At each 14-tick return,
the old answer R and the bits six and eight cells farther right
give the new answer !(R && !S && T). These cells and the whole
higher payload can be set independently at the initial visit.
-/
namespace Rule30.PortWrite.Gate
open Plan.Packed (pack pack_lt)
open Packed

def first := card false true
def second := card true false

def operation (r s t : Bool) : Bool := !(r && !s && t)

def input (r s t : Bool) (v : Bits) : Bits :=
  fun i => if i<9 then (0x3e + r.toNat + 64*s.toNat + 256*t.toNat).testBit i
    else v (i-9)

def readyWord (x : Nat) :=
  (x &&& 0xbe == 0x3e) ||
  [0x002,0x022,0x03f,0x06f,0x07f,0x082,0x0a2,0x0bf,0x0e2,0x0ef,
   0x102,0x122,0x13f,0x16f,0x17f,0x182,0x1a2,0x1ff,0x042].contains x

def Ready (v : Bits) := readyWord (pack v 9)=true

def next (v : Bits) := second.update (first.update v)

def act (x : Nat) := write true false (write false true x)


set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

private theorem restored (u : Fin 2048) :
    readyWord (write true false (16*u.val+5)%512)=true := by
  decide +revert +kernel

private theorem choice (u : Fin 512) (h : readyWord u.val=true) (e : Fin 16) :
    let x := 512*e.val+u.val
    write false true x%16=5 ∧
    (act x).testBit 0=operation (x.testBit 0) (x.testBit 6) (x.testBit 8) := by
  decide +revert +kernel


variable {v : Bits}

theorem convert (h : pack v 4=5) : Ready (second.update v) := by
  let x := pack v 15
  have hx : x<32768 := pack_lt _ _
  have s : Fits v x 15 := packed _ _
  have a := (show Fits v x 4 from fun i hi => s i (by omega)).low
  change pack v 4=x%16 at a
  rw [h] at a
  have b := (Fits.card (n:=9) s true false).low
  change pack (second.update v) 9=write true false x % 512 at b
  unfold Ready
  rw [b]
  have e := restored ⟨x/16,by omega⟩
  dsimp only at e
  rwa [show 16*(x/16)+5=x by omega] at e

theorem Ready.command (h : Ready v) :
    pack (first.update v) 4=5 ∧
    next v 0=operation (v 0) (v 6) (v 8) := by
  let x := pack v 13
  have hx : x<8192 := pack_lt _ _
  have s : Fits v x 13 := packed _ _
  have d : pack v 9=x%512 :=
    (show Fits v x 9 from fun i hi => s i (by omega)).low
  rw [Ready,d] at h
  have a := choice ⟨x%512,by omega⟩ h ⟨x/512,by omega⟩
  dsimp only at a
  rw [show 512*(x/512)+x%512=x by omega] at a
  have q := Fits.card (n:=7) s false true
  refine ⟨(show Fits (first.update v) (write false true x) 4 from
    fun i hi => q i (by omega)).low.trans a.1,?_⟩
  rw [s 0 (by decide),s 6 (by decide),s 8 (by decide)]
  exact ((Fits.card (n:=1) q true false) 0 (by decide)).trans a.2

theorem Ready.restored (h : Ready v) : Ready (next v) := convert h.command.1

theorem entry (r s t : Bool) (v : Bits) :
    Ready (input r s t v) ∧
    input r s t v 0=r ∧ input r s t v 6=s ∧ input r s t v 8=t ∧
    suffix (input r s t v) 9=v := by
  have h : Fits (input r s t v) (0x3e+r.toNat+64*s.toNat+256*t.toNat) 9 := by
    intro i hi
    rw [input,if_pos hi]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Ready,h.low]
    cases r <;> cases s <;> cases t <;> decide
  · rw [h 0 (by decide)]
    cases r <;> cases s <;> cases t <;> decide
  · rw [h 6 (by decide)]
    cases r <;> cases s <;> cases t <;> decide
  · rw [h 8 (by decide)]
    cases r <;> cases s <;> cases t <;> decide
  · funext i
    rw [suffix,input,if_neg (by omega),Nat.add_sub_cancel_left]

end Rule30.PortWrite.Gate
