import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardLand
import Rule30.LampStopBorrowBellEighteenPort

/-!
A stationary reading of the 18-tick memory, widened to 29
sites so that the waiting field excludes it on every earlier
tick. Its first 28 sites are common to both stored values.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Chime
open Ruler (frame)
open Packet (Has evolve agree)
open Weighted (chunk)
open Zero (Pending)
open Rule30.LampStop.Borrow.Bell
set_option Elab.async false
set_option maxRecDepth 9200
set_option maxHeartbeats 24000000

def mark := 0x3537fa5
def Quiet (x : Row) (j : Int) := ¬ Has x j 28 mark
def Fires (x : Row) := Eighteen.High x ∧ Has x (-36) 28 mark

variable {x y : Row} {j i : Int} {n u v a d e t k s : Nat} {b : Bool}

theorem stable (h : Eighteen.Fits x (Eighteen.board b)) :
    Has x (-36) 28 mark := by
  have g : ∀b : Bool,∀i : Fin 28,mark.testBit i.val=Eighteen.board b (-36+↑i.val) :=
    by decide +kernel
  intro i l
  rw [h _ (by omega)]
  exact g b ⟨i,l⟩

theorem onTime (h : ∀i,i<7 → x i=Eighteen.launchPad i) (e : x 7=b) (t : Nat) :
    Fires (Rule30.run x t) ↔ (∃n : Nat,t=21+18*n) ∧ b=true := by
  rw [Fires,Eighteen.signal h e]
  constructor
  · exact And.left
  intro z
  refine ⟨z,?_⟩
  obtain ⟨⟨n,rfl⟩,_⟩ := z
  rw [run_add]
  exact stable (Eighteen.rolling (Eighteen.enter h e) n)

theorem exclude {b : Nat} (h : Has x j 28 b)
    (l : b % (2^28) ≠ mark % (2^28)) : Quiet x j := by
  intro e
  apply l
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases r : i<28
  · rw [h i r,e i r]
  simp [r]

theorem Quiet.copy (p : Quiet x j) (e : ∀i,j≤i → i<j+28 → y i=x i) :
    Quiet y j := by
  intro g
  exact p (fun i l=>(g i l).trans (e _ (by omega) (by omega)))

theorem absent : ∀u : Fin 12,∀i : Fin 326,
    (evolve pair u.val >>> i.val) % (2^28) ≠ mark % (2^28) := by decide +kernel

theorem clear (j i : Int) (t : Nat) : Quiet (frame (field j) t) i := by
  rw [subperiod]
  let k := ((i-j)%326).toNat
  let z := i-↑k
  have a : (z-j)%326=0 := by unfold z k;omega
  have u := Dial.advance (b:=354) (double j z a) (t%12) (by omega)
  apply exclude _ (absent ⟨t%12,by omega⟩ ⟨k,by unfold k;omega⟩)
  intro b l
  dsimp only
  rw [Nat.testBit_shiftRight,u _ (by unfold k;omega),show z+↑(k+b:Nat)=i+↑b by unfold z;omega]

def differs (w d e : Nat) := (w >>> d) % (2^14) ≠ (mark >>> e) % (2^14)

theorem mismatch (h : Has x j n u) (b : d+14≤n) (l : e+14≤28)
    (q : j+↑d=i+↑e) (z : differs u d e) : Quiet x i := by
  intro g
  apply z
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  by_cases m : k<14
  · rw [h _ (by omega),g _ (by omega),show j+↑(d+k:Nat)=i+↑(e+k:Nat) by omega]
  simp [m]

instance (w d e : Nat) : Decidable (differs w d e) := by unfold differs;infer_instance

theorem front : ∀k : Fin 48,
    (evolve first k.val >>> (96-k.val)) % (2^14) ≠
      (mark >>> 0) % (2^14) := by decide +kernel
theorem rear : ∀k : Fin 96,48≤k.val →
    (evolve (near (12*(k.val/12))) (k.val%12) >>> (96-k.val)) % (2^14) ≠
      (mark >>> 0) % (2^14) := by decide +kernel

theorem inner : ∀r : Fin 102,66≤r.val → differs (inside r.val) (101-r.val) 0 := by decide +kernel
theorem dormant : ∀r : Fin 66,
    differs (evolve (Drive.stock (r.val/12)) (r.val%12)) (66-r.val) 14 := by decide +kernel
theorem active : ∀v : Bool,∀r : Fin 66,12*v.toNat≤r.val →
    let t := r.val-12*v.toNat
    let u := chunk 160 (Drive.front v) (t/3)
    80-r.val+2*(t%3)≤u.1 ∧ differs (evolve u.2 (t%3)) (66-r.val) 14 := by decide +kernel

def seen (r : Nat) := history 43 Port.drive 0x5747094b8bd r
def receiver (j : Int) := view Eighteen.launchPad (7-(j-193))

theorem endImage : agree 43 0x9018858969 (seen 42)=true := by decide +kernel
theorem border (j : Int) : Has (receiver j) (j-236) 43 0x9018858969 := by
  have g : ∀i : Fin 43,(0x9018858969:Nat).testBit i.val=Eighteen.launchPad (-36+↑i.val) :=
    by decide +kernel
  intro i l
  rw [receiver,view,show 7-(j-193)+(j-236+↑i)= -36+↑i by omega]
  exact g ⟨i,l⟩

theorem rightTest : ∀a v : Bool,∀r : Fin 14,
    differs (evolve (Port.stock a v) r.val) (13-r.val) 14 := by decide +kernel
theorem leftTest : ∀r : Fin 42,14≤r.val → differs (seen r.val) (42-r.val) 0 := by decide +kernel

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Chime
