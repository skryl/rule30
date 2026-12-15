import Rule30.TwoSixValveNorSchema

/-!
The initial input slot for the halt bit is always zero. Fill it
at a fresh address by a formula on the program and pointer bits
only. All later alarms are computed by the general update.
-/
namespace Rule30.Two.Six.Valve.Nor.Register
open Arithmetic (Tape)
open Ray.Field (Board Calibrated)
open Ray (Table)
open Log (Entry)

def skip (m d : Nat) := m+2+d+1
def total (m d : Nat) := skip m d+size m d
def blank (m d : Nat) : Layout := ⟨total m d,size m d,fun j => skip m d+j⟩

def prime (m : Nat) : Layer :=
  ⟨1,alarm m,fun _ i => i,fun _ t =>
    Ray.done (Ray.ROM.decode t m (Ray.ROM.takeLabel (fun k => t (Ray.ROM.length m+k)) m))⟩

def base (m d : Nat) : Layout :=
  let b := (prime m).next (blank m d)
  ⟨b.top,size m d,fun j => if j=alarm m then b.get 0 else skip m d+j⟩

variable {s : Board} {m d a b : Nat}

def raw (p : Table m) (e : Entry m) : Tape :=
  fun i => if i=alarm m then false else record p e i

theorem blank_valid (m d : Nat) : (blank m d).Valid := by
  change 0<total m d ∧ ∀ j, j<size m d → skip m d+j<total m d
  unfold total skip
  constructor
  · omega
  intro j l
  omega

theorem base_valid (m d : Nat) : (base m d).Valid := by
  have e := (prime m).valid (blank_valid m d)
  refine ⟨e.1,?_⟩
  intro j l
  change j<size m d at l
  simp only [base]
  split
  · exact e.get 0
  exact Nat.lt_of_lt_of_le ((blank_valid m d).2 j l) (Block.lower ..)

theorem first (p : Table m) (e : Entry m) :
    (prime m).update (raw p e) 0=record p e (alarm m) := by
  let t := clip (alarm m) (raw p e)
  have eq (i : Nat) (l : i<alarm m) : t i=record p e i := by
    simp only [t,clip,if_pos l,raw,if_neg (Nat.ne_of_lt l)]
  have h : Ray.ROM.decode t m=p := by
    apply Ray.ROM.recover
    intro i l
    exact (eq i (by unfold alarm;omega)).trans (rom p e l)
  have r : Ray.ROM.takeLabel (fun i => t (Ray.ROM.length m+i)) m=e.1 := by
    apply Ray.ROM.take_eq
    intro i l
    exact (eq _ (by unfold alarm;omega)).trans (pointer p e l)
  change Ray.done (Ray.ROM.decode t m (Ray.ROM.takeLabel (fun k => t (Ray.ROM.length m+k)) m))=_
  rw [h,r,record,frame,if_neg (by unfold alarm;omega),if_neg (by omega),if_pos rfl]

theorem primed (h : Calibrated s) (p : Table m) (e : Entry m)
    (l : Stores s (blank m d) a (raw p e))
    (g : Layer.Run s (blank m d) (prime m) a b) :
    Stores s (base m d) b (record p e) := by
  obtain ⟨x,_,y⟩ := g.result h (blank_valid m d) l
  intro j
  by_cases q : j=alarm m
  · subst j
    have r : alarm m<size m d := by unfold size start;omega
    simp only [Layout.get,base,if_pos r,if_pos rfl]
    exact (x 0).trans (first p e)
  have r : (base m d).get j=(blank m d).get j := by simp [Layout.get,base,blank,q]
  rw [r,y _ ((blank_valid m d).get j),l,raw,if_neg q]

end Rule30.Two.Six.Valve.Nor.Register
