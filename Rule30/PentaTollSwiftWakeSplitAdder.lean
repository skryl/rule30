import Rule30.PentaTollSwiftWakeSplitTable

/-!
At every return, an actual carry copy and the stored lower digit
meet on the two sides of a zero. The very next Rule 30 update takes
their XOR. They cannot both be high, so this is a raw nonzero test
of the two-digit answer. It is complemented one tick later.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split
open Clock Carrier
set_option Elab.async false
set_option maxHeartbeats 1500000

def testTime (n : Nat) := 36+8*n
def mode (w : List Inputs) := bitC (near w 1)

variable {x : Row} {a b c : Bool}

theorem readout (h : Prefix x (finalWord a b c)) :
    x 3=(a && b) ∧ x 27=(a && b) ∧ x 28=false ∧ x 29=lower a b c := by
  have e : ∀ a b c : Bool,(finalWord a b c).testBit 3=(a && b) ∧
      (finalWord a b c).testBit 27=(a && b) ∧ (finalWord a b c).testBit 28=false ∧
      (finalWord a b c).testBit 29=lower a b c := by decide +kernel
  have v := e a b c
  rw [h 3 (by decide),h 27 (by decide),h 28 (by decide),h 29 (by decide)] at v
  exact v

theorem localZero (r : Root x) (h : Prefix x (finalWord a b c)) :
    ray x 1 29=((a && b) || lower a b c) ∧
    ray x 2 29= !((a && b) || lower a b c) := by
  obtain ⟨_,u,v,y⟩ := readout h
  have k : ray x 1 29=((a && b) || lower a b c) := by
    rw [show 1=0+1 by rfl,advance,show ray x 0=x by funext i;simp [ray,run],
      show (29:Int)-2=27 by decide,show (29:Int)-1=28 by decide,u,v,y]
    cases a <;> cases b <;> cases c <;> decide
  have q := stepPrefix r h
  have z : ray x 1 27=true ∧ ray x 1 28=false := by
    have e : ∀ a b c : Bool,(move (finalWord a b c)).testBit 27=true ∧
      (move (finalWord a b c)).testBit 28=false := by decide +kernel
    have f := e a b c
    rw [q 27 (by decide),q 28 (by decide)] at f
    exact f
  refine ⟨k,?_⟩
  rw [show 2=1+1 by rfl,advance,show (29:Int)-2=27 by decide,
    show (29:Int)-1=28 by decide,z.1,z.2,k]
  simp [localRule]

theorem again (w : List Inputs) (a b : Bool) (n : Nat) :
    Prefix (ray (row w a b) (testTime n)) (finalWord a b (mode w)) := by
  intro j l
  have e := (recurring w a b).times n
  rw [testTime,e j (by omega)]
  exact settled w a b j l

theorem adder (w : List Inputs) (a b : Bool) (n : Nat) :
    let x := row w a b
    let t := testTime n
    let s := lower a b (mode w)
    ray x t 3=(a && b) ∧ ray x t 27=(a && b) ∧ ray x t 28=false ∧
      ray x t 29=s ∧ ray x (t+1) 29=((a && b) || s) ∧
      ray x (t+2) 29= !((a && b) || s) := by
  have h := again w a b n
  obtain ⟨r,p,q,g⟩ := readout h
  have v := localZero ((rooted w a b).after _) h
  rw [←Carrier.add,←Carrier.add] at v
  exact ⟨r,p,q,g,v⟩

theorem half (w : List Inputs) (h : mode w=false) (a b : Bool) (n : Nat) :
    let x := row w a b
    let t := testTime n
    ray x t 27=(a && b) ∧ ray x t 28=false ∧ ray x t 29=(a ^^ b) ∧
      ray x (t+1) 29=(a || b) ∧ ray x (t+2) 29= !(a || b) := by
  have e := (adder w a b n).2
  rw [h,show lower a b false=(a ^^ b) by simp [lower],
    show ((a && b) || (a ^^ b))=(a || b) by cases a <;> cases b <;> decide] at e
  exact e

theorem arithmetic (w : List Inputs) (h : mode w=false) (a b : Bool) (n : Nat) :
    let x := ray (row w a b) (testTime n)
    (x 29).toNat+2*(x 27).toNat=a.toNat+b.toNat := by
  obtain ⟨c,_,s,_⟩ := half w h a b n
  dsimp only
  rw [c,s]
  cases a <;> cases b <;> decide

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split
