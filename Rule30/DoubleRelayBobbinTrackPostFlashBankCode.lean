import Rule30.DoubleRelayBobbinTrackPostFlashBankSource
import Rule30.DoubleRelayBobbinTrackPostFlashAlarm
import Rule30.CompassQueueFlareReelCode

/-! Fixed exteriors and linear size for the entire experiment.
Neither the code nor the four-site wake detector uses a selected rank. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false


def width (n : Nat) := (east n+8).toNat

private def raw (x : Bits → Row) (size : Bits → Nat) : Encoding where
  left.bits := List.ofFn fun i : Fin 143 => bit (37-↑i.val)
  left.positive := by rw [List.length_ofFn];decide
  right.bits := [false]
  right.positive := by decide
  start _ := 0
  data w := List.ofFn fun i : Fin (size w) =>
    x w i.val

def code := raw (fun w => row (Reel.collect w)) (fun w => width (Reel.collect w).length)

theorem size (n : Nat) :
    2107*n+2779≤width n ∧ width n≤2107*n+2921 ∧
    4225*n+5557≤deadline n ∧ deadline n≤4225*n+5841 := by
  simp only [width,east,mouth,deadline,Pin.due,Pin.place,date]
  omega

private theorem rawEq (x : Bits → Row) (m : Bits → Nat) (w : Bits)
    (l : ∀ j<0,x w j=bit (38+j)) (r : ∀j≥(m w:Int),x w j=false) :
    (raw x m).row w=x w := by
  funext j
  rw [Encoding.row]
  dsimp only [raw]
  split
  · rename_i e
    rw [l _ e]
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show (↑(j-0).toNat:Int)=j by omega]
  rename_i u
  rw [List.length_ofFn] at u
  rw [r _ (by omega)]
  simp [Period.read]

theorem encoded (v : Bits) : code.row (Reel.input v)=row v := by
  rw [code,rawEq]
  · rw [Reel.retained]
  · exact fun j h => prior _ _ (by omega)
  exact fun j l => blank _ _ (by unfold width at l;omega)

theorem awake (v : Bits) (t : Nat) :
    (∃k,t≤k ∧ alarm (run (code.row (Reel.input v)) k)=true) ↔
    Halts CTS.next CTS.halted (CTS.initial Reel.program (Reel.input v)) := by
  have h := (fits _).ready (aperture v).1
  rw [encoded,Flash.recurring h,←Column.equivalence h,physical]

theorem later {u v : Bits} (e : u.length=v.length) (cut : Nat) :
    (∃k,cut≤k ∧ alarm (trial u v k)=true) ↔ true ∉ v := by
  constructor
  · rintro ⟨k,l,p⟩
    by_cases h : v.length≤passed k
    · rw [full e h] at p
      exact (Reel.halts v).mp ((awake v cut).mp ⟨k,l,by rwa [encoded]⟩)
    let w := splice u v (passed k)
    have g := (fits _).ready (aperture w).1
    change alarm (run (row w) k)=true at p
    by_cases r : true∈w
    · have z : ¬rings (row w) := by rw [←Column.equivalence g,signal];simp [r]
      exact False.elim (Bool.false_ne_true ((Flash.quiet g z k).symm.trans p))
    have u' := (clocks w).1 r
    have a := (Flash.exact g).mpr u'.2
    have b := (size w.length).2.2.1
    have f : w.length=v.length := length e _
    have y : k<deadline w.length := by unfold passed at *;omega
    exact False.elim (Bool.false_ne_true ((a.2 _ y).symm.trans p))
  intro l
  obtain ⟨k,b,q⟩ := (awake v (cut+65*v.length)).mpr ((Reel.halts _).mpr l)
  rw [encoded] at q
  exact ⟨k,by omega,by rw [full e (by unfold passed;omega)];exact q⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
