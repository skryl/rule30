import Rule30.CompassQueueFlareForkSource
import Rule30.CompassQueueFlareRetryScan

/-! The natural launch and the alternative launch have the same
fixed header. They differ at tap 2 and once more below tap 12. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Fork
open Fast (Top Clock)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false

def fuel (b : Bool) := if b then seed else seed ^^^ 2^34
def board (b : Bool) := Retry.Anchor.put (fuel b)
def code : Encoding := { Retry.Anchor.code with
  data := fun w => List.ofFn fun i : Fin 84 => board (w.head?.getD false) ↑i.val }

theorem placed (b : Bool) : code.row [b]=board b := by
  funext i
  rw [Encoding.row]
  simp only [code,Retry.Anchor.code,List.length_ofFn,List.head?_cons,Option.getD_some]
  split
  · rename_i h
    simp only [board,Retry.Anchor.put,h,if_true,Period.read,List.get_eq_getElem,
      List.getElem_ofFn,List.length_ofFn,Quick.Seven.Library.Steer.base]
    congr 2
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show (↑(i-0).toNat:Int)=i by omega]
  have u : fuel b<2^42 := by cases b <;> decide
  rw [board,Retry.Anchor.put,if_neg (by omega),if_neg (by omega),Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le u (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp [Period.read]

def clock (b : Bool) : Clock where
  x := board b
  d := 83
  P := 8
  E := Binary.age 0 [b]
  H := (Retry.Anchor.supply (fuel b)).returns (k:=41) (by cases b <;> decide +kernel)
  B j := (83-Retry.Anchor.inspect (2^(3+j))).toNat
  L j := by
    have e := Retry.Anchor.deep (2^(3+j))
    have s : 0≤(↑(2^(3+j):Nat):Int) := Int.ofNat_nonneg _
    rw [show 8*2^j=2^(3+j) by rw [Nat.pow_add],
      show 83-↑(83-Retry.Anchor.inspect (2^(3+j))).toNat=
        Retry.Anchor.inspect (2^(3+j)) by omega]
    exact Retry.Anchor.changed (Retry.Anchor.prepared _) _

theorem mounted : Mount (clock true) 42 :=
  ⟨Retry.Anchor.supply _,rfl,rfl,rfl⟩

theorem input (b : Bool) : (clock b).tap 1=76 ∧ board b 76=b := by
  have q : Top (clock b).x 42 (fuel b) := Retry.Anchor.supply _
  refine ⟨(clock b).locate (q.higher 34) 1 ?_,(q 34).trans ?_⟩
  · rw [show (clock b).P=8 from rfl];cases b <;> decide +kernel
  cases b <;> decide

theorem toggle : Copy.flip (board true) 76=board false := by
  rw [board,show (76:Int)=42+↑(34:Nat) by decide,Retry.Anchor.switch]
  rfl

theorem loaded (b : Bool) : Binary.Loaded (clock b) program := by
  have q : Top (clock b).x 42 (fuel b) := Retry.Anchor.supply _
  have g : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (fuel b).testBit (41+i.val))=Fast.raw program := by cases b <;> decide +kernel
  refine Eq.trans ?_ g
  unfold Binary.table
  congr 1
  funext i
  rw [show (clock b).d+↑i.val=42+↑(41+i.val:Nat) by rw [show (clock b).d=83 from rfl];omega,q]

private theorem repeatAt : Ray.walk seed 65536=seed :=
  Fast.Film.verify (w:=42) (n:=17) (by decide +kernel)

private theorem rank12 : Ray.walk (seed>>>2) 32768=(seed>>>2) ^^^ 1 :=
  Fast.Film.verify (w:=40) (n:=16) (by decide +kernel)

namespace Mount
variable {c : Clock} {a : Int} (h : Mount c a)
include h

theorem locate (r j : Nat)
    (v : Ray.walk (seed>>>j) (8*2^r)=(seed>>>j) ^^^ 1) : c.tap r=a+↑j :=
  c.locate (h.upper.higher j) _ (by rw [h.period];exact v)

theorem taps :
    c.tap 2=a+24 ∧ c.tap 3=a+22 ∧ c.tap 4=a+20 ∧ c.tap 5=a+19 ∧ c.tap 6=a+16 :=
  ⟨h.locate 2 24 (by decide +kernel),h.locate 3 22 (by decide +kernel),
   h.locate 4 20 (by decide +kernel),h.locate 5 19 (by decide +kernel),
   h.locate 6 16 (by decide +kernel)⟩

theorem guard : c.tap 13<a ∧ c.tap 12=a+2 := by
  refine ⟨?_,h.locate 12 2 rank12⟩
  have v := (c.change 13).1
  rw [Clock.row,h.period,show 8*2^13=65536 by decide] at v
  apply Int.lt_of_not_ge
  intro e
  obtain ⟨i,p⟩ : ∃ i : Nat,c.tap 13=a+↑i := ⟨(c.tap 13-a).toNat,by omega⟩
  rw [p,h.upper.run,repeatAt,h.upper] at v
  contradiction

end Mount

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Fork
