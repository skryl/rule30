import Rule30.DrumEastLampStreamArchive

/-! A local clock for the outgoing answers. We certify the 95 sites west
of the input pin by five *forward* command observations. Left permutivity
makes their joint preimage unique once the right continuation is fixed. -/
namespace Rule30.DrumEast.Lamp.Stream.Reader
open DrumMirror.Rail (Tape Held)
open Recurrent (frame frame_add frame_zero)
open Packet (Has evolve agree)
open Plan.Packed (ones join)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def crop (z d n : Nat) := (z >>> d) &&& ones n

theorem part {x : Row} {j : Int} {n z : Nat} (h : Has x j n z) (d m : Nat) (l : d+m≤n) :
    Has x (j+d) m (crop z d m) := by
  intro i hi
  simp only [crop,Nat.testBit_and,Nat.testBit_shiftRight,Plan.Packed.ones_bit,hi,
    decide_true,Bool.and_true,h (d+i) (by omega)]
  congr 1
  omega

theorem same {x : Row} {j : Int} {n z u : Nat} (h : Has x j n z) (g : Has x j n u) :
    z &&& ones n = u &&& ones n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<n
  · simp [hi,h i hi,g i hi]
  simp [hi]

/-- Inspect a command by advancing only the protected western strip. -/
theorem command {x : Row} {qs ys : List Nat} (h : Tape x (qs++ys))
    (ok : qs.all safe=true) (k : Nat) (l : k<qs.length) :
    Has (frame x k) (-19) 19 qs[k] := by
  induction qs generalizing x k with
  | nil => contradiction
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.cons_append] at h
    obtain ⟨a,b⟩ := h.next ok.1
    cases k with
    | zero => rw [frame_zero];exact a
    | succ k =>
      rw [List.getElem_cons_succ,show k+1=1+k by omega,frame_add]
      exact ih b ok.2 k (by simpa using l)

/-- Two preparations agreeing east of the command strip and showing the
same commands at the same times agree on the whole strip. -/
theorem recover {x y : Row} {n : Nat} (east : ∀i,0≤i → x i=y i)
    (read : ∀k,k<n → ∀i : Nat,i<19 → frame x k (-19+i)=frame y k (-19+i)) :
    ∀j : Nat,j≤19*n → ∀i : Int,-(j:Int)≤i → x i=y i := by
  intro j hj
  induction j with
  | zero => exact east
  | succ j ih =>
    intro i l
    by_cases e : -(j:Int)≤i
    · exact ih (by omega) i e
    let k := j/19
    have v : k<n := by unfold k;omega
    let d := 18-j%19
    have w := read k v d (by unfold d;omega)
    unfold frame at w
    have p : -19+(d:Int)-6*k=i+↑(13*k:Nat) := by unfold k d;omega
    rw [p] at w
    have a := Routing.Op.edge x y (13*k) (i+↑(13*k:Nat))
      (fun r u => ih (by omega) r (by omega))
    rw [w,Int.add_sub_cancel] at a
    exact (show ∀u v w : Bool,(u ^^ u)=(v ^^ w) → v=w by decide) _ _ _ a

def stock (m : Mode) (f : Bool) : Nat := match m with
  | .copy => if f then 36210762437440556868282568048 else 6428355415717971839126908785
  | .front => if f then 24901076937174068337903846120 else 26282841477206960850081085437
  | .rear => if f then 8651555934210295254769823767 else 9958430341672754365042865322

def mark (m : Mode) (f : Bool) : Nat := match m with
  | .copy => if f then 28842837922600 else 16988323792634
  | .front => if f then 7857043047595 else 9938641800340
  | .rear => if f then 18038015258838 else 25513814323259

def tip (c : Bool) := if c then 139741856 else 139739808
def block (m : Mode) (f c : Bool) := join 1 95 (stock m f) (tip c)

theorem initial : ∀a b c,agree 28 (hand a b c) (tip c)=true := by decide +kernel

theorem shape (m : Mode) (f : Bool) : (route m f).length=5 := by cases m <;> cases f <;> rfl

theorem safeRoute (m : Mode) (f : Bool) : (route m f).all safe=true := by
  have h := safeFinish m f
  rw [finish,List.all_append,Bool.and_eq_true] at h
  exact h.1

theorem checkCommands (m : Mode) : ∀f c,∀k : Fin 5,
    crop (evolve (block m f c) (13*k.val)) (76-19*k.val) 19=(route m f)[k.val]! := by
  cases m <;> decide +kernel

theorem checkMark (m : Mode) : ∀f c,
    crop (evolve (block m f c) 32) 11 45=mark m f := by
  cases m <;> decide +kernel

theorem strip {x : Row} {ys : List Nat} {m : Mode} {a b c f : Bool}
    (h : Held x (route m f++ys) 720 (hand a b c)) :
    Has x (-95) 123 (block m f c) := by
  let y : Row := fun i => if i<0 then (stock m f).testBit (i+95).toNat else x i
  have west : Has y (-95) 95 (stock m f) := by
    intro i l
    simp only [y,if_pos (show -95+(i:Int)<0 by omega),
      show (-95+(i:Int)+95).toNat=i by omega]
  have right : Has y 0 28 (tip c) := by
    intro i l
    rw [h.data.replace (by decide) (initial a b c) i l]
    exact (if_neg (show ¬(0+(i:Int)<0) by omega)).symm
  have trial : Has y (-95) 123 (block m f c) := west.append right
  have read (k : Nat) (l : k<5) (i : Nat) (v : i<19) :
      frame x k (-19+i)=frame y k (-19+i) := by
    have e : k<(route m f).length := by rw [shape];exact l
    have r := checkCommands m f c ⟨k,l⟩
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem e,
      Option.getD_some] at r
    have p := part (trial.after (m:=95-19*k) (13*k) (by omega))
      (76-19*k) 19 (by omega)
    rw [← command h.tape (safeRoute m f) k e i v,← r,p i v,frame]
    congr 1
    omega
  have u := recover (n:=5) (x:=x) (y:=y) (fun i hi => (if_neg (by omega)).symm) read
  intro i hi
  exact (trial i hi).trans (u 95 (by decide) _ (by omega)).symm

/-- The entire 45-cell mark is independent of the operands. -/
theorem stamp {x : Row} {ys : List Nat} {m : Mode} {a b c f : Bool}
    (h : Held x (after m f++ys) 720 (hand a b c)) :
    Has (run x 32) (-52) 45 (mark m f) := by
  rw [after,finish,List.append_assoc,List.append_assoc] at h
  have p := part ((strip h).after (m:=56) 32 (by decide)) 11 45 (by decide)
  rw [checkMark] at p
  exact p

/-- The new pin, its interaction with both earlier records, and both
earlier records are four physical taps concurrent with the mark. -/
theorem taps : ∀a b c,let z := evolve (hand a b c) 32
    z.testBit 0=c ∧ z.testBit 11=xor c (a && b) ∧ z.testBit 30=b ∧ z.testBit 40=a := by
  decide +kernel

end Rule30.DrumEast.Lamp.Stream.Reader
