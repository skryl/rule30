import Rule30.TwoFiveVelocityCarryOrbit

/-! The selected duration writes a neighboring three-bit payload.
The write keeps both its control cell and the guarded signal alive.
There is a separate raw target bit and an untouched middle cell. -/
namespace Rule30.Two.Feedback.Five.Arrival.Carry
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass
open Packet Plan.Packed
open Ruler (frame)

def tape (a b c : Bool) := seat false true true (board a b c)
def Loaded (x : Row) (a b c : Bool) := Equipped x false true true 5 (board a b c)

variable {x : Row} {a b c : Bool} {m : Nat}

theorem Loaded.hit (h : Loaded x a b c) (r : Record (size (4*m)) x) :
    Has (strike x (4*m)) 179 5 (atGate (update a c m) b c) := by
  have e (k : Int) (hk : 179≤k) : Arrival.upper x false true true k=board a b c k := by
    rw [Arrival.upper]
    split
    · exact Equipped.load h (by omega) (by assumption)
    exact (board.top _ _ _ _ (by omega)).symm
  intro i hi
  rw [(Equipped.tap h).cover r (by omega),Ruler.same e _ _ (by omega)]
  exact read a b c m i hi

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem payloadTable (u v w : Bool) (s : Fin 128) :
    let z := join 1 5 (atGate u v w) (word false true true)
    agree 3 (Packet.evolve (join 1 24 z s.val) 14) (payload u v w)=true := by
  cases u <;> cases v <;> cases w <;> decide +revert

private theorem write (low : Has x 179 5 (atGate a b c))
    (high : Has x 184 19 (word false true true)) :
    frame x 14 179=a ∧ frame x 14 180=b ∧ frame x 14 181=c := by
  let s := Center.Reverse.word x 203 7
  have hs : s<128 := Center.Reverse.short ..
  have k : Has x 203 7 s := fun _ hi => Center.word_bit _ _ hi
  have e := ((low.append high).append k).after (m:=3) 14 (by decide)
  have out := e.replace (Nat.le_refl _) (payloadTable a b c ⟨s,hs⟩)
  have table (u v w : Bool) :
      (payload u v w).testBit 0=u ∧ (payload u v w).testBit 1=v ∧ (payload u v w).testBit 2=w :=
    by decide +revert +kernel
  obtain ⟨p,q,r⟩ := table a b c
  exact ⟨(out 0 (by decide)).symm.trans p,(out 1 (by decide)).symm.trans q,
    (out 2 (by decide)).symm.trans r⟩

/-- For n=4m, the live count m controls a Toffoli write into a.
The guarded bit at zero reports whether m was positive. -/
theorem Loaded.send (h : Loaded x a b c) (r : Record (size (4*m)) x) :
    let y := resume x (4*m)
    y (-3)=(a ^^ (decide (m%2=1) && !c)) ∧ y (-2)=b ∧ y (-1)=c ∧
      y 0=decide (0<m) ∧ y 1=true := by
  have f := h.hit r
  have g := (Equipped.tap h).sense r
  have high2 : Has (strike x (4*m)) 182 2 (digit false) := by
    have tab (u v w : Bool) (i : Fin 2) :
        (digit false).testBit i.val=(atGate u v w).testBit (3+i.val) := by
      decide +revert +kernel
    intro i hi
    rw [show (182:Int)+i=179+↑(3+i:Nat) by omega,←f _ (by omega)]
    exact tab _ _ _ ⟨i,hi⟩
  obtain ⟨u,v,w⟩ := write f g.fit
  have s := (g.contact high2).send
  rw [Bool.false_xor,show decide (0<4*m)=decide (0<m) by exact decide_eq_decide.mpr (by omega)] at s
  exact ⟨u,v,w,s⟩

theorem copies (h : Loaded x false true false) (r : Record (size (4*m)) x)
    (odd : m=0 ∨ m%2=1) :
    let y := resume x (4*m)
    y (-3)=decide (0<m) ∧ y (-2)=true ∧ y 0=decide (0<m) ∧ y 1=true := by
  obtain ⟨a,b,_,s⟩ := h.send r
  rw [Bool.not_false,Bool.and_true,Bool.false_xor,
    show decide (m%2=1)=decide (0<m) by exact decide_eq_decide.mpr (by omega)] at a
  exact ⟨a,b,s⟩

end Rule30.Two.Feedback.Five.Arrival.Carry
