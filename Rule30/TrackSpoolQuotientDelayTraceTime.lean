import Rule30.TrackSpoolQuotientDelayTrace

/-!
The two forced writes are changes by a known mask once the five
observed cells have been parsed. Consequently even these causal tests
preserve the entire higher-order payload on the original tap positions.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Compact.Trace
open Order (Word)
open HiddenTile HiddenFollow.Phase
open Arithmetic (Unitriangular Transform)
open HiddenTile.Relay (put)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def mask (b : Bool) : Arithmetic.Tape := fun i => if i=7 then b else false
def early (m : Marks) := (m.a || m.b) ^^ m.e
def late (m : Marks) := more m.e m.a m.b ^^ m.f
def transform (m : Marks) : Transform := fun v =>
    Arithmetic.act (Time.trigger 2) (Time.toggle (mask (late m))
      (Time.follow 2 (Time.toggle (mask (early m)) v)))

theorem law (m : Marks) : Unitriangular (transform m) :=
  (((Time.lawful _).comp (Time.inductiveLaw 2)).comp (Time.lawful _)).comp
    (Arithmetic.control (Time.trigger 2))

variable {x : Row} {a b : Bool}

theorem replace {u : Bool} (h : x (-8)=u) (e : Bool) :
    Time.west (put x (-8) e) 0=Time.toggle (mask (u ^^ e)) (Time.west x 0) := by
  funext i
  rw [Time.west,put,Time.toggle,Time.west,mask]
  by_cases k : i=7
  · subst i
    change (if (-8:Int) = -8 then e else x (-8)) = (x (-8) ^^ (if 7=7 then u ^^ e else false))
    rw [if_pos rfl,if_pos rfl,h]
    cases u <;> cases e <;> rfl
  rw [if_neg k,if_neg (by omega),Bool.xor_false]

theorem lastStep (h : Strip x 0 16 (Select.advance State.low.code 2)) :
    Time.west (frame x 1) 0=Arithmetic.act (Time.trigger 2) (Time.west x 0) := by
  have a := h 0 (by decide)
  have b := h 1 (by decide)
  simp only [Int.natCast_zero,Int.natCast_one,Int.add_zero] at a b
  funext i
  rw [Time.west,HiddenTile.advance,Ruler.origin,localRule,Arithmetic.act]
  congr 1
  match i with
  | 0 =>
    rw [Arithmetic.drive,Time.trigger]
    simp only [←a,←b]
    congr 2 <;> omega
  | 1 =>
    rw [Arithmetic.drive,Time.trigger,Time.west]
    simp only [←a]
    congr 2 <;> omega
  | i+2 =>
    rw [Arithmetic.drive,Time.west,Time.west]
    congr 2 <;> omega

theorem formula (h : Strip x (-12) 12 (cells a b)) (p : State.low.On x 0) (e f : Bool) :
    Time.west (execute x e f) 0=transform ⟨a,b,e,f⟩ (Time.west x 0) := by
  have j : State.low.On (put x (-8) e) 0 := by
    intro i l
    rw [put,if_neg (by omega)]
    exact p i l
  have u : Strip (put (frame (put x (-8) e) 2) (-8) f) 0 16 (Select.advance State.low.code 2) := by
    intro i l
    rw [put,if_neg (by omega)]
    exact (Select.steps j 2) i l
  have k : x (-8)=(a || b) := (h 4 (by decide)).trans (Compact.checked a b).1
  have v : frame (put x (-8) e) 2 (-8)=more e a b :=
    ((second h e) 4 (by decide)).trans (checked a b e f).2.2.1
  rw [execute,lastStep u,replace v,Time.post j (by decide),replace k]
  rfl

def recover (A n : Nat) (x : Row) :=
  (Time.dial A).decode (fun y => transform (observe x) (Time.phase A y)) (Time.west x 0) n

theorem retained {A d : Nat} (h : Strip x (-12) 12 (cells a b)) (p : State.low.On x 0)
    (u : Time.west x 0=Time.phase A ((Time.dial A).state d)) (e f : Bool) (n : Nat) :
    recover A n (execute x e f)=d%2^n := by
  rw [recover,(test h e f).1,formula h p,u]
  exact (Time.dial A).read (delay:=fun v => transform ⟨a,b,e,f⟩ (Time.phase A v))
    (((Time.lawful _).comp (Time.law A)).comp (law _)) _ _ _ (fun _ _ => rfl)

end Rule30.TrackSpool.Quotient.Delay.Compact.Trace
