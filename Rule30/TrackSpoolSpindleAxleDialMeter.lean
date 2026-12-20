import Rule30.TrackSpoolSpindleAxleDialBoard

/-!
A four-phase receiver for arbitrary multiples of twelve ticks. Two raw
rays store the residue. The exit trit adds its bit and the three raw
result bits appear together 26 ticks later. The two low bits then
control a further update at the site immediately to their west.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter
open Ruler (frame)
open Packet (Has trit agree evolve)
open Weighted (seam chunk)
open Plan.Packed (join)
set_option maxHeartbeats 1300000
set_option maxRecDepth 6200

def digit (n : Nat) : Fin 4 := ⟨n%4,by omega⟩
def stock : Fin 4 → Nat
  | 0 => 0x348cf6
  | 1 => 0x3a9cb0
  | 2 => 0x32aaef
  | 3 => 0x3f19fe

def pad (z : Fin 4) := Plan.Packed.join 1 24 (stock z) (seam 0)
def seed (z : Fin 4) (b : Bool) :=
  Plan.Packed.join 1 48 (pad z) (trit.state (Ruler.pulse (!b)))
def Head (x : Row) (j : Int) (z : Fin 4) := Has x (j-48) 24 (stock z)
def Border (x : Row) (j : Int) := Has x (j-24) 24 (seam 0)
def Clock (x : Row) (j : Int) (n : Nat) := ∀k,k≤n → Border (frame x (12*k)) j

theorem next : ∀z : Fin 4,agree 24 (evolve (pad z) 12) (stock (digit (z.val+1)))=true := by
  decide +kernel

theorem table : ∀z : Fin 4,∀b : Bool,
    let a := chunk 64 (seed z b) 8
    let v := evolve a.2 2
    let m := z.val+b.toNat
    26≤a.1 ∧ (stock z).testBit 19=z.val.testBit 0 ∧
      (stock z).testBit 3=z.val.testBit 1 ∧ v.testBit 19=m.testBit 0 ∧
      v.testBit 18=m.testBit 1 ∧ v.testBit 16=m.testBit 2 ∧ v.testBit 21=b ∧
      (v.testBit 18 || v.testBit 19)=decide (m%4≠0) := by
  decide +kernel

variable {x : Row} {j : Int} {z : Fin 4} {m n a : Nat} {b : Bool}

theorem Head.padReady (h : Head x j z) (e : Border x j) : Has x (j-48) 48 (pad z) := by
  have u : Has x (j-48+↑(24:Nat)) 24 (seam 0) := by
    rw [show j-48+↑(24:Nat)=j-24 by omega];exact e
  exact Packet.Has.append h u

theorem Head.advance (h : Head x j z) (e : Border x j) :
    Head (frame x 12) j (digit (z.val+1)) :=
  (Dial.advance (b:=24) (h.padReady e) 12 (by decide)).replace (Nat.le_refl _) (next z)

theorem Head.elapsed (h : Head x j (digit a)) (e : Clock x j n) :
    Head (frame x (12*n)) j (digit (a+n)) := by
  induction n with
  | zero => simpa [Ruler.origin] using h
  | succ n ih =>
    have v := (ih (fun k l => e k (by omega))).advance (e n (by omega))
    rw [Nat.mul_succ,Ruler.add,show digit (a+(n+1))=digit ((digit (a+n)).val+1) by
      apply Fin.ext;unfold digit;dsimp;omega]
    exact v

def Branch (x : Row) (j : Int) (d : Fin 4) (b : Bool) :=
  let m := d.val+b.toNat
  let y := frame x 26
  x (j-29)=d.val.testBit 0 ∧ x (j-45)=d.val.testBit 1 ∧
    y (j-29)=m.testBit 0 ∧ y (j-30)=m.testBit 1 ∧ y (j-32)=m.testBit 2 ∧
    y (j-27)=b ∧ (y (j-30) || y (j-29))=decide (m%4≠0) ∧
    frame x 27 (j-31)=(y (j-31) ^^ decide (m%4≠0))

theorem gate (x : Row) (j : Int) :
    frame x 1 (j-31)=(x (j-31) ^^ (x (j-30) || x (j-29))) := by
  simp only [frame,run,step,localRule,Int.natCast_one,
    show j-31+1=j-30 by omega,show j-30-1=j-31 by omega,show j-30+1=j-29 by omega]

theorem branch (h : Head x j z) (e : Border x j)
    (r : Has x j 16 (trit.state (Ruler.pulse (!b)))) : Branch x j z b := by
  have u := h.padReady e
  have y : Has x (j-48) 64 (seed z b) :=
    u.append (by rw [show j-48+↑(48:Nat)=j by omega];exact r)
  obtain ⟨fit,l,m,i,k,c,s,o⟩ := table z b
  have v := Dial.advance (b:=22) (clip y 8 (by omega)) 2 (by omega)
  rw [←Ruler.add,show 3*8+2=26 by rfl] at v
  let z0 := evolve (chunk 64 (seed z b) 8).2 2
  have eq (a : Nat) (d : Int) (g : a<22) (p : ↑a+d=48) :
      frame x 26 (j-d)=z0.testBit a := by
    rw [show j-d=j-48+↑a by omega]
    exact (v _ g).symm
  have p : (frame x 26 (j-30) || frame x 26 (j-29))=decide ((z.val+b.toNat)%4≠0) := by
    rw [eq 18 _ (by decide) (by decide),eq 19 _ (by decide) (by decide)]
    exact o
  refine ⟨?_,?_,(eq 19 _ (by decide) (by decide)).trans i,
    (eq 18 _ (by decide) (by decide)).trans k,(eq 16 _ (by decide) (by decide)).trans c,
    (eq 21 _ (by decide) (by decide)).trans s,p,?_⟩
  · rw [show j-29=j-48+↑(19:Nat) by omega,←h _ (by decide),l]
  · rw [show j-45=j-48+↑(3:Nat) by omega,←h _ (by decide),m]
  rw [show 27=26+1 by rfl,Ruler.add,gate,p]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter
