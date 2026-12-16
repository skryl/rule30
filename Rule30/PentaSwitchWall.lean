import Rule30.PentaSwitchRoute

/-! One common physical plate. The data and mode bits
are fixed at installation. Each diagnostic changes only one later
site, keeping the entire earlier trajectory. -/
namespace Rule30.Penta.Switch
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open Rotor.Front.Pair.Compass.Queue.Flare
open Tidepool (Film Free intervene)
set_option Elab.async false

def payload (p b : Bool) : Row := fun j => (raw p b).testBit j.toNat
def row (p b : Bool) := Tidepool.install 7090 (payload p b)
def branch (p b f : Bool) := once (row p b) 227184 f
def film (p b f g : Bool) := twice (row p b) 227184 f g

theorem driven (p b f : Bool) :
    branch p b f=intervene (run (row p b)) 187 227394 f := rfl

theorem drivenAgain (p b f g : Bool) :
    film p b f g=intervene (branch p b f) 1323 228524 g := rfl

theorem ordinary (p b : Bool) : branch p b false=run (row p b) :=
  (Free.initial _).off 187 227394

theorem single (p b f : Bool) : film p b f false=branch p b f :=
  (firstFree (row p b) 227184 f).off 1136 228524

theorem packed (p b : Bool) : Top (payload p b) 0 (raw p b) := by
  intro i
  simp [payload]

theorem port : Tidepool.start 7090=227192 := by decide +kernel

theorem east (p b : Bool) : Top (row p b) 227192 (raw p b) := by
  intro i
  rw [row,←port,Tidepool.literal _ _ _ (by omega),payload];simp

theorem pins (p b : Bool) (j : Int) :
    row p b j=if j=227202 then !p else
      if j=227203 ∨ j=227208 ∨ j=227210 then !b else row false false j := by
  by_cases l : j<227192
  · rw [if_neg (by omega),if_neg (by omega)]
    exact Tidepool.common _ _ _ _ (by rw [port];omega)
  obtain ⟨i,rfl⟩ : ∃i : Nat,j=227192+↑i := ⟨(j-227192).toNat,by omega⟩
  rw [east,east]
  by_cases k : i<22
  · exact (show ∀u v : Bool,∀i : Fin 22,
      (raw u v).testBit i.val=if 227192+(i.val:Int)=227202 then !u else
        if 227192+(i.val:Int)=227203 ∨ 227192+(i.val:Int)=227208 ∨ 227192+(i.val:Int)=227210
        then !v else (raw false false).testBit i.val by decide +kernel) p b ⟨i,k⟩
  have h (u v : Bool) : raw u v < 2^i :=
    Nat.lt_of_lt_of_le ((show ∀u v : Bool,raw u v<2^22 by decide) u v)
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [if_neg (by omega),if_neg (by omega),Nat.testBit_lt_two_pow (h p b),
    Nat.testBit_lt_two_pow (h false false)]

theorem loaded (p b : Bool) : Top (row p b) 227201 (data p b) := by
  have g := (east p b).higher 9
  rw [show (227192:Int)+↑(9:Nat)=227201 by decide,
    show raw p b >>> 9=data p b by cases p <;> cases b <;> decide] at g
  exact g

theorem reaches (p b f g : Bool) : film p b f g 7090 227190=(!(output p (b ^^ f) ^^ g)) := by
  have q := (link (payload p b) f g).read
  rw [show Pin.place 7090=227190 by decide +kernel,reads (packed p b),certificate] at q
  exact q

theorem signal (p b f g : Bool) :
    Pin.Passage.Verdict (fun u => film p b f g u 2) (!(output p (b ^^ f) ^^ g)) 461467 := by
  have q := (link (payload p b) f g).record
  rw [reads (packed p b),certificate,show Pin.due 7090=461467 by decide +kernel] at q
  exact q

end Rule30.Penta.Switch
