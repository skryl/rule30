import Rule30.QueueDialFreshHead

/-! The rightmost disagreement at the command's own entry date is the next marker. No future probe or rank arithmetic is needed to locate it. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
open Pulse (Word)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
local notation "meter" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 800000

namespace Entry
variable (p : CTS.Program) (w : Word)

theorem place (n : Nat) (b : Bool) (v : Word) (e : flow p w n=b::v) :
    rank p w (n+1)=arrival (Gauge.rank p w n) b := by rw [rank,e];rfl

theorem odd (j : Nat) (b : Bool) (v : Word) :
    ∃k,Gong.release j (b::v)=2^(arrival j b)*(2*k+1) := by
  rw [Gong.release,body]
  cases b
  · refine ⟨1+2*body v,?_⟩
    change 2^j*(4+2*0+8*body v+2)=2^(j+1)*_
    rw [Nat.pow_succ,Nat.mul_assoc]
    congr 1;omega
  refine ⟨body v/2,?_⟩
  change 2^j*(4+2*1+8*body v+2)=2^(j+3)*_
  rw [Nat.pow_add _ j 3,show 2^3=8 from rfl,Nat.mul_assoc]
  congr 1
  have := twice v;omega

theorem mismatch (n : Nat) (b : Bool) (v : Word) (e : flow p w n=b::v) :
    Rightmost (Wake.field p w (Gauge.age p w n)) (meter p w).x
      (-↑(mark p w (n+1)+1:Nat)) := by
  obtain ⟨k,h⟩ := odd (Gauge.rank p w n) b v
  rw [Wake.field,pin,place p w n b v e,Gauge.age,e,h]
  have f := Cursor.detect (meter p w) (arrival (Gauge.rank p w n) b) k 0
  rwa [Nat.zero_add,(meter p w).zero] at f

theorem target (n : Nat) (b : Bool) (v : Word) (e : flow p w n=b::v) (m : Nat) :
    (mark p w n<m ∧ station p w (Gauge.age p w n) m) ↔ m=mark p w (n+1) := by
  have l := Wake.entry p w n
  have g := mismatch p w n b v e
  have a : Wake.carry p w (Gauge.age p w n) (mark p w (n+1))=true :=
    (Wake.correct p w _ _ l).mpr (fun i h => g.2 i (by omega))
  have h : station p w (Gauge.age p w n) (mark p w (n+1)) := by
    refine ⟨a,?_⟩
    cases k : Wake.localBit p w (Gauge.age p w n) (mark p w (n+1))
    · have c : Wake.carry p w (Gauge.age p w n) (mark p w (n+1)+1)=true := by
        rw [Wake.stage,a,k];rfl
      exact False.elim (g.1 ((Wake.correct p w _ _ l).mp c _ (by omega)))
    rfl
  constructor
  · exact fun u => unique p w _ _ _ l u.2 h
  rintro rfl
  exact ⟨forward p w n,h⟩

end Entry

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
