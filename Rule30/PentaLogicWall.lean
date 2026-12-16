import Rule30.PentaLogicRoute

/-! Two literal inputs and a duplicated program bit on one common
Tidepool receiver. Every remaining initial cell is fixed. -/
namespace Rule30.Penta.Logic
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

def payload (p a b : Bool) : Row := fun j => (raw p a b).testBit j.toNat
def row (p a b : Bool) := Tidepool.install 6872 (payload p a b)

theorem packed (p a b : Bool) : Top (payload p a b) 0 (raw p a b) := by
  intro i
  simp [payload]

theorem port : Tidepool.start 6872=220107 := by decide +kernel

theorem east (p a b : Bool) : Top (row p a b) 220107 (raw p a b) := by
  intro i
  rw [row,←port,Tidepool.literal _ _ _ (by omega),payload];simp

theorem pins (p a b : Bool) (j : Int) :
    row p a b j=if j=220125 then a else if j=220124 then b else
      if j=220118 ∨ j=220119 then p else row false false false j := by
  by_cases l : j<220107
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact Tidepool.common _ _ _ _ (by rw [port];omega)
  obtain ⟨i,rfl⟩ : ∃i : Nat,j=220107+↑i := ⟨(j-220107).toNat,by omega⟩
  rw [east,east]
  by_cases k : i<22
  · exact (show ∀u v w : Bool,∀i : Fin 22,
      (raw u v w).testBit i.val=if 220107+(i.val:Int)=220125 then v else
        if 220107+(i.val:Int)=220124 then w else
        if 220107+(i.val:Int)=220118 ∨ 220107+(i.val:Int)=220119 then u else
          (raw false false false).testBit i.val by decide +kernel) p a b ⟨i,k⟩
  have h (u v w : Bool) : raw u v w < 2^i :=
    Nat.lt_of_lt_of_le ((show ∀x y z : Bool,raw x y z<2^22 by decide) u v w)
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
    Nat.testBit_lt_two_pow (h ..),Nat.testBit_lt_two_pow (h ..)]

theorem loaded (p a b : Bool) : Top (row p a b) 220116 (data p a b) := by
  have g := (east p a b).higher 9
  rw [show (220107:Int)+↑(9:Nat)=220116 by decide,
    show raw p a b >>> 9=data p a b by cases p <;> cases a <;> cases b <;> decide] at g
  exact g

theorem reaches (p a b : Bool) : run (row p a b) 6872 220105=(!output p a b) := by
  rw [row,←show Pin.place 6872=220105 by decide +kernel,
    Tidepool.stationary _ Channel.authorized.slot _ (Nat.le_refl _),
    Channel.ordinary (packed p a b),certificate,Bool.xor_false]

theorem signal (p a b : Bool) :
    Pin.Passage.Verdict (fun u => run (row p a b) u 2) (!output p a b) 447079 ∧
    Pin.Passage.Verdict (Pin.Passage.movie (row p a b) 1312 221428) (output p a b) 447079 := by
  have u := Tidepool.movieRecord (payload p a b) Channel.authorized.slot
  have v := Channel.authorized.movie (payload p a b)
  have t : Pin.due 6872=447079 := by decide +kernel
  rw [Channel.ordinary (packed p a b),certificate,Bool.xor_false,t] at u
  rw [Channel.editedRead (packed p a b),certificate,Bool.xor_true,Bool.not_not,t,
    show (1329:Int)+Pin.shift 6872 6=221428 by decide +kernel] at v
  exact ⟨u,v⟩

end Rule30.Penta.Logic
