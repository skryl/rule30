import Rule30.TwoFeedbackDense

/-!
A nine-state moving packet. The four command words have lengths
1, 3, 4 and 4. Each command consumes 19 cells in 13 ticks.
Only four sites are needed to distinguish the labels.
-/
namespace Rule30.Two.Feedback.Nine
open Recurrent Control Packet Plan.Packed Routing Routing.Op
set_option Elab.async false

abbrev State := Fin 9
abbrev Key := Fin 4

def width (s : State) := [12,11,13,13,13,14,12,11,13][s.val]!
def packet (s : State) := [2254,1428,8026,6584,568,8552,2104,1848,2024][s.val]!
def Key.codes (k : Key) : List Nat :=
  [[288470],[332238,288470,288470],[240558,288470,288470,288470],
   [280053,288470,288470,288470]][k.val]!
def Key.act (k : Key) (s : State) : State :=
  [1,2,0,4,5,6,7,8,3,
   3,6,2,4,5,0,7,8,1,
   0,1,5,6,3,8,7,4,8,
   2,0,1,6,6,8,7,3,5][9*k.val+s.val]!

theorem width_le (s : State) : width s≤14 := by decide +revert +kernel
theorem width_ge (s : State) : 11≤width s := by decide +revert +kernel

structure Held (x y : Row) (s : State) : Prop where
  base : LeftEq x y
  data : Has x 0 (width s) (packet s)

def address (a b c d : Bool) : State :=
  [0,0,0,6,0,1,5,3,0,0,0,4,0,2,8,7][a.toNat+2*b.toNat+4*c.toNat+8*d.toNat]!
def read (x : Row) := address (x 4) (x 5) (x 8) (x 9)

theorem Held.readout {x y : Row} {s : State} (h : Held x y s) : read x=s := by
  have a := width_ge s
  have t : ∀ r : State,address ((packet r).testBit 4) ((packet r).testBit 5)
      ((packet r).testBit 8) ((packet r).testBit 9)=r := by decide +kernel
  have b := t s
  rw [h.data 4 (by omega),h.data 5 (by omega),h.data 8 (by omega),h.data 9 (by omega)] at b
  exact b

theorem Key.safe (k : Key) : k.codes.all Dense.safe=true := by decide +revert +kernel

/- An empty plan requests an exact check of the remaining cone.
There are at most 128 completions for each of the exceptional steps. -/
private def test (p : String) (a n m : Nat) :=
  if p="" then
    decide (∀ r : Fin (2^(m+26-n)),
      agree m (evolve (join 1 n a r.val) 13) (evolve a 13)=true)
  else (Stride.elapsed (Stride.parse p)==13) &&
       Stride.checkSteps (evolve a 13) m n a (Stride.parse p)

private theorem advance {x : Row} {a n m : Nat} {p : String}
    (h : Has x (-19) n a) (ok : test p a n m=true) :
    Has (frame x 1) 0 m (evolve a 13) := by
  have z : Has (run x 13) (-6) m (evolve a 13) := by
    unfold test at ok
    split at ok
    · rw [decide_eq_true_eq] at ok
      let r : Fin (2^(m+26-n)) :=
        ⟨pack (fun i => x (-19+n+i)) (m+26-n),pack_lt _ _⟩
      have g : Has x (-19+n) (m+26-n) r.val := fun j l => by simp [r,pack_bit,l]
      exact ((h.append g).after (m:=m) 13 (by omega)).replace (Nat.le_refl m) (ok r)
    rw [Bool.and_eq_true,beq_iff_eq] at ok
    have b := Stride.sound h ok.2
    rw [ok.1] at b
    exact b
  intro j l
  rw [z j l,frame]
  congr 1;omega

private def check (s : State) : List Nat → Dense.Steps → Nat → Nat → Bool
  | [],[],n,a => decide (width s≤n) && agree (width s) a (packet s)
  | q::qs,(m,p)::ps,n,a =>
    let z := join 1 19 q a
    test p z (19+n) m && check s qs ps m (evolve z 13)
  | _,_,_,_ => false

private theorem execute {s : State} {qs : List Nat} {ps : Dense.Steps}
    {x y : Row} {n a : Nat} (u : qs.all Dense.safe=true)
    (h : LeftEq x (Dense.load qs y)) (v : Has x 0 n a)
    (ok : check s qs ps n a=true) : Held (frame x qs.length) y s := by
  induction qs generalizing x ps n a with
  | nil =>
    cases ps with
    | nil =>
      rw [List.length_nil,frame_zero]
      rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨h,v.replace ok.1 ok.2⟩
    | cons => contradiction
  | cons q qs ih =>
    cases ps with
    | nil => contradiction
    | cons mp ps =>
      rcases mp with ⟨m,p⟩
      rw [List.all_cons,Bool.and_eq_true] at u
      rw [check,Bool.and_eq_true] at ok
      obtain ⟨f,g⟩ := readied (Dense.shielded u.1) h
      have z : Has x (-19) 19 q := f
      have e : LeftEq (frame x 1) (Dense.load qs y) := by
        intro i hi
        have l := g i hi
        change run x 13 (i+13-19)=_ at l
        rw [show i+13-19=i-6 by omega] at l
        exact l
      rw [List.length_cons,Nat.add_comm,frame_add]
      exact ih u.2 e (advance (z.append v) ok.1) ok.2

private def plans (k : Key) (s : State) : Dense.Steps := [
  [(13,"13333")],
  [(13,"31333")],
  [(15,"33313")],
  [(13,"")],
  [(15,"13333")],
  [(14,"13333")],
  [(12,"33313")],
  [(13,"33331")],
  [(14,"13333")],
  [(15,"13333"),(18,"13333"),(19,"13333")],
  [(14,"31333"),(13,"13333"),(12,"")],
  [(15,"33331"),(17,"31333"),(17,"13333")],
  [(12,""),(14,"13333"),(14,"13333")],
  [(14,"1313311"),(14,"13333"),(16,"13333")],
  [(14,"13333"),(14,"1131133"),(15,"13333")],
  [(13,"33313"),(13,"13333"),(13,"33133")],
  [(14,"33133"),(16,"33331"),(18,"13333")],
  [(12,"13333"),(10,"1131133"),(12,"13333")],
  [(14,"13333"),(18,"31333"),(19,"31333"),(20,"13333")],
  [(14,"31333"),(13,"13333"),(15,"33313"),(13,"13333")],
  [(15,"33331"),(16,"13333"),(16,"13333"),(16,"13333")],
  [(12,""),(14,"31333"),(16,"13333"),(15,"13333")],
  [(14,"13333"),(13,"13333"),(13,"33331"),(14,"13333")],
  [(14,"13333"),(12,""),(12,"33313"),(13,"33331")],
  [(13,"33313"),(11,"13333"),(13,"33331"),(13,"33133")],
  [(11,"33331"),(13,"33331"),(14,"13333"),(13,"13333")],
  [(14,"33313"),(12,""),(12,"33313"),(13,"33331")],
  [(13,"13333"),(15,"13333"),(13,"13333"),(13,"13333")],
  [(13,"31333"),(14,"13333"),(16,"13333"),(17,"13333")],
  [(15,"33313"),(17,"13333"),(18,"13333"),(18,"13333")],
  [(12,""),(14,"13333"),(16,"13333"),(15,"13333")],
  [(15,"13333"),(14,"13333"),(16,"13333"),(15,"13333")],
  [(12,"13333"),(12,"33133"),(13,"33133"),(13,"33331")],
  [(14,"33313"),(15,"13333"),(13,"13333"),(13,"33133")],
  [(13,"33133"),(13,"13333"),(13,"33331"),(14,"13333")],
  [(14,"13333"),(14,"33133"),(13,"13333"),(15,"13333")]][9*k.val+s.val]!

set_option maxHeartbeats 12000000 in
private theorem checked (k : Key) (s : State) :
    check (k.act s) k.codes (plans k s) (width s) (packet s)=true :=
  by decide +revert +kernel

theorem Key.execute {x y : Row} {s : State} {k : Key}
    (h : Held x (Dense.load k.codes y) s) :
    Held (frame x k.codes.length) y (k.act s) :=
  Nine.execute k.safe h.base h.data (checked k s)

end Rule30.Two.Feedback.Nine
