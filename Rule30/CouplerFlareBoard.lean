import Rule30.CouplerFlareDecode

/-! Optional direct transmitter. Starting at the instant of writing
the literal bits gives sixteen ordinary finite patches with the same
exteriors. The four message cells are the only varying sites. -/
namespace Rule30.Coupler.FlareMark
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false


def address : Word → Fault
  | [a,b,c,d] => ⟨(a.toNat+2*(!b).toNat+4*(!c).toNat+8*d.toNat)%16, Nat.mod_lt _ (by decide)⟩
  | _ => 0

def reference : Nat := 0x191e3b9ddc362a029db6404687d58dc244233a45cf52498d41
def packed (f : Fault) := reference ^^^ mask f

def background : Period where
  bits := List.ofFn fun i : Fin 143 => bit (241-↑i.val)
  positive := by rw [List.length_ofFn];decide

def transmitter : Encoding where
  left := background
  right := Watched.code.right
  start _ := site 0
  data w := List.ofFn fun i : Fin 197 => (packed (address w)).testBit i.val

theorem format (a b c d : Bool) : pattern (address [a,b,c,d])=[a,b,c,d] := by
  revert a b c d;decide +kernel

theorem index (f : Fault) : address (pattern f)=f := by revert f;decide +kernel

theorem stored (f : Fault) : Top (trial 0 f) (site 0) (packed f) := by
  have h := progress 0 f 0 (by decide)
  rw [run,walkEdit,show Rounds.walk (repeatCycle 15) 5=reference by decide +kernel] at h
  exact h

theorem margin (f : Fault) : Base (trial 0 f) (site 0) 242 := by
  have w := ((enter 0).1.prefix 5 (by decide)).1
  rw [←run_add] at w
  intro i u
  rw [trial,same f (by omega) (by omega) (by omega) (by omega)]
  exact w i u

theorem fits (f : Fault) : packed f<2^197 := by revert f;decide +kernel

theorem transmit (w : Word) : transmitter.row w=trial 0 (address w) := by
  funext i
  rw [Encoding.row]
  dsimp only [transmitter]
  split
  · rename_i h
    rw [margin _ _ h]
    simp only [background,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Flare.same (by omega)
  rename_i k
  have q := stored (address w) (i-site 0).toNat
  rw [show site 0+↑(i-site 0).toNat=i by omega] at q
  rw [q]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
  rename_i h
  rw [List.length_ofFn] at h
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (fits _)
    (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp [Watched.code,Period.read]

theorem fixed (w v : Word) (i : Int) (a : i≠198) (b : i≠197) (c : i≠195) (d : i≠192) :
    transmitter.row w i=transmitter.row v i := by
  rw [transmit,transmit,trial,trial]
  rw [same (address w) (by unfold site;omega) (by unfold site;omega)
      (by unfold site;omega) (by unfold site;omega),
    same (address v) (by unfold site;omega) (by unfold site;omega)
      (by unfold site;omega) (by unfold site;omega)]

theorem literal (a b c d : Bool) :
    values 0 (transmitter.row [a,b,c,d])=[a,b,c,d] := by
  rw [transmit,replaced,format]

end Rule30.Coupler.FlareMark
