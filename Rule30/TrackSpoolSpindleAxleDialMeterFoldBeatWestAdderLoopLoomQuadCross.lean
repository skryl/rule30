import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadCrossPath

/-!
Swap the incoming role of the two data channels. An ordinary
one-bit inversion reads the former high bit. The former low bit
survives five rays to its east after the entire instruction.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad.Cross
open Commands (Op)
open Carrier (ray)
open Packet (Has)
open Plan.Packed (join)
set_option maxRecDepth 8200
set_option maxHeartbeats 3200000

def flip : Instruction := ⟨true,(false,false),[]⟩
def last := Register.pulses "333331030310030"
def stream (p : Stream) := lower 3 (cat path (lower 7 (emit flip p)))
def sleeve (r : Reg) : Span := match r.lo,r.hi with
  | false,false => (7,0x18)
  | true,false => (8,0xc)
  | false,true => (9,0xd6)
  | true,true => (9,0x196)
def after (r : Reg) := last.foldl extend (sleeve r)

theorem pulses (p : Stream) : lower 3 (cat last p)=emit flip p := by
  have z : D (cat last p)=rails flip p := by
    funext i
    by_cases h : i<8
    · have u : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
      rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    have e : skip 8 (D (cat last p))=skip 8 (rails flip p) := by
      rw [skip_D]
      have d : last=Register.pulses "33333103"++zero::short flip.data := rfl
      rw [d,catList,show skip 8 (cat (Register.pulses "33333103")
        (cat (zero::short flip.data) p))=cat (zero::short flip.data) p from skip_cat _ _,
        rails,show 8=(selectRail (polarity flip.data flip.invert)).length from rfl,skip_cat]
    exact congrFun e k
  change D (D (D (cat last p)))=_
  rw [z];rfl

theorem sameStem {n : Nat} {p q : Stream} (f : Same n p q) : stem n p=stem n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stem,stem,f.lower (m:=1) (k:=n) (by omega) 0 (by decide),
      ih (fun i g=>f i (by omega))]

theorem foreground (p : Stream) : stem 7 (emit flip p)=0x249 := by
  have e : Same 0 p (fun _=>zero) := fun _ h=>by omega
  have f := (e.cat last).lower (m:=7) (k:=3) (by decide)
  rw [←pulses,sameStem f]
  decide +kernel

theorem position (r : Reg) :
    20+(sleeve r).1≤(place r).1 ∧
    Packet.agree 14 (place r).2 0x249 ∧
    Packet.agree 8 ((place r).2 >>> 14) (48+128*r.hi.toNat) ∧
    Packet.agree (sleeve r).1 ((place r).2 >>> 20) (sleeve r).2 ∧
    2≤(sleeve r).1 ∧ 13≤(after r).1 ∧ (after r).2.testBit 12=r.lo := by
  obtain ⟨l,h⟩ := r
  cases l <;> cases h <;> decide +kernel

variable {x : Row} {t : Nat} {j : Int} {p : Stream} {r : Reg}

theorem ready {h : Bool} (a : Known x t j (8,48+128*h.toNat)) :
    read8 x t j=entry false h := by
  rw [read8,read4,read4]
  have f (i : Nat) (l : i<8) : ray x t (j+↑(i+1:Nat))=(48+128*h.toNat).testBit i := by
    rw [show j+↑(i+1:Nat)=j+1+↑i by omega]
    exact (a i l).symm
  simp only [Int.add_assoc]
  cases h <;>
    exact Prod.ext (Prod.ext (f 0 (by decide))
      (Prod.ext (f 1 (by decide))
        (Prod.ext (f 2 (by decide)) (f 3 (by decide)))))
      (Prod.ext (f 4 (by decide)) (Prod.ext (f 5 (by decide))
        (Prod.ext (f 6 (by decide)) (f 7 (by decide)))))

theorem enter (g : Slot x t j (stream p) r) :
    Held x (t+29) (j+20) (emit flip p) r.hi ∧
    Known x (t+29) (j+26) (sleeve r) := by
  obtain ⟨e,k⟩ := travel g
  obtain ⟨l,u,v,w,b,_⟩ := position r
  have a : Has (ray x (t+29)) (j+6+1) (2*7) (stem 7 (emit flip p)) := by
    rw [foreground];exact Packet.Has.replace k (by omega) u
  have s := rise e a
  have d := ready (h:=r.hi) (behind (n:=14) k (by omega) v)
  have z := behind (n:=20) k l w
  rw [show j+6+2*↑(7:Nat)=j+20 by omega] at s
  rw [show j+6+↑(14:Nat)=j+20 by omega] at d
  rw [show j+6+↑(20:Nat)=j+26 by omega] at z
  exact ⟨⟨s,d⟩,z⟩

theorem transfer (g : Slot x t j (stream p) r) :
    Held x (t+29) (j+20) (emit flip p) r.hi ∧
    ray x (t+38) (j+30)=(!r.hi) ∧
    Held x (t+44) (j+26) p (!r.hi) ∧
    Known x (t+44) (j+26) (after r) ∧ ray x (t+44) (j+39)=r.lo := by
  obtain ⟨h,z⟩ := enter g
  obtain ⟨a,_,_,d⟩ := h.step
  have e : now flip.data (flip.input r.hi)=(!r.hi) ∧ flip.flag r.hi=(!r.hi) := by
    cases r.hi <;> decide
  rw [e.1,show t+29+9=t+38 by omega,show j+20+10=j+30 by omega] at a
  rw [e.2,show t+29+flip.cost=t+44 by rfl,show j+20+6=j+26 by omega] at d
  refine ⟨h,a,d,?_⟩
  have v : Starts last := by intro q;exact ⟨rfl,rfl,rfl⟩
  have k := h.input
  rw [←pulses] at k
  obtain ⟨w,_⟩ := openLane (p:=p) v k h.data
  rw [show j+20+6=j+26 by omega] at w
  have out : Known x (t+44) (j+26) (after r) := z.sweep w
  obtain ⟨_,_,_,_,_,l,f⟩ := position r
  have q := out 12 (by omega)
  rw [f,show j+26+1+↑(12:Nat)=j+39 by omega] at q
  exact ⟨out,q.symm⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad.Cross
