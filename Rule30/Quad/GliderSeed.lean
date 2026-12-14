import Rule30.Quad.GliderCompiler

/-! A finite input between two fixed periodic backgrounds. Only
two literal sites change with a,b. Their NOR supplies the initial
accumulator. One optional identity gate aligns the left background. -/
namespace Rule30.Quad.Glider.Courier
open Packet Plan.Packed Ruler

def trigger (a b : Bool) : Nat :=
  0x3d67fb833e24 ||| (a.toNat <<< 46) ||| (b.toNat <<< 47)

def source (j : Int) (a b : Bool) : Row := fun i =>
  if i<j+48 then (trigger a b).testBit (i-j).toNat else false

def initial (j : Int) (ops : List Op) (a b : Bool) :=
  pull (source j a b) (compile j ops) j

private theorem triggerCheck (a b : Bool) :
    agree 46 (trigger a b) (trigger false false)=true ∧
    (trigger a b).testBit 46=a ∧ (trigger a b).testBit 47=b ∧
    agree 46 (update 1 (trigger a b)) (mark (!(a || b)))=true := by
  decide +revert +kernel

theorem upper (j : Int) (ops : List Op) (a b : Bool) :
    Has (initial j ops a b) j 48 (trigger a b) := by
  intro i hi
  rw [initial,pull_high _ _ _ _ (by omega),source,if_pos (by omega),
    show (j+↑i-j).toNat=i by omega]

theorem launch (j : Int) (ops : List Op) (a b : Bool) :
    Machine (frame (initial j ops a b) 1) j (!(a || b)) ops :=
  ⟨(after (upper j ops a b) 1 (m:=46) (by decide)).replace (Nat.le_refl _)
    (triggerCheck a b).2.2.2,pull_low _ _ _⟩

theorem independent (j : Int) (ops : List Op) (a b : Bool) :
    initial j ops a b (j+46)=a ∧ initial j ops a b (j+47)=b ∧
    ∀ k,k≠j+46 → k≠j+47 → initial j ops a b k=initial j ops false false k := by
  have h := upper j ops a b
  have x := h.replace (by decide) (triggerCheck a b).1
  have y := upper j ops false false
  refine ⟨(h 46 (by decide)).symm.trans (triggerCheck a b).2.1,
    (h 47 (by decide)).symm.trans (triggerCheck a b).2.2.1,?_⟩
  intro k hk lo
  by_cases a1 : k<j
  · have u : source j a b j=source j false false j := by
      simp [source,show j<j+48 by omega]
      cases a <;> cases b <;> decide
    have v : source j a b (j+1)=source j false false (j+1) := by
      simp [source,show j+1<j+48 by omega,show (j+1-j).toNat=1 by omega]
      cases a <;> cases b <;> decide
    exact pull_same _ u v k a1
  by_cases a2 : k<j+48
  · have r := (x (k-j).toNat (by omega)).symm.trans (y (k-j).toNat (by omega))
    rwa [show j+↑(k-j).toNat=k by omega] at r
  rw [initial,initial,pull_high _ _ _ _ (by omega),pull_high _ _ _ _ (by omega),
    source,source,if_neg a2,if_neg a2]

def identity : Op := ⟨false,false,false⟩

def pad (ops : List Op) := if ops.length%2=1 then ops else ops++[identity]

theorem pad_odd (ops : List Op) : (pad ops).length%2=1 := by
  unfold pad
  split
  · assumption
  rw [List.length_append,List.length_cons,List.length_nil]
  omega

theorem result_append (q : Bool) (xs ys : List Op) :
    result q (xs++ys)=result (result q xs) ys := by
  induction xs generalizing q with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append,result,ih]

theorem pad_result (ops : List Op) (q : Bool) : result q (pad ops)=result q ops := by
  unfold pad
  split
  · rfl
  rw [result_append,result,result]
  cases result q ops <;> rfl

def originAt (ops : List Op) : Int := -514*↑(pad ops).length-3934

def delay (ops : List Op) := 1+33*(pad ops).length

def cutoff (ops : List Op) := (pad ops).length+7+delay ops

def seed (ops : List Op) (a b : Bool) := initial (originAt ops) (pad ops) a b

theorem release (ops : List Op) (a b : Bool) :
    let y := frame (seed ops a b) (delay ops)
    let j := endpoint (originAt ops) (pad ops).length
    Track y j 0 ∧ Port y j (result (!(a || b)) ops) := by
  have h := (launch (originAt ops) (pad ops) a b).finish
  dsimp only at h ⊢
  rw [←add,pad_result] at h
  exact h

theorem tails (ops : List Op) (a b : Bool) (i : Int) :
    (i< -562*↑(cutoff ops) → seed ops a b i=road 0 i) ∧
    (originAt ops+48≤i → seed ops a b i=false) := by
  constructor
  · intro hi
    have x := (release ops a b).1.rewind
    have eq : endpoint (originAt ops) (pad ops).length-562*↑(delay ops)=
        0-562*↑(cutoff ops) := by unfold endpoint originAt cutoff;omega
    rw [eq] at x
    have y : Track (road 0) 0 0 := Track.of_road (by intro k _;rw [Int.sub_zero])
    have z := y.skip (cutoff ops)
    have a1 : (0+35*delay ops)%46=(0+36*cutoff ops)%46 := by
      have u := pad_odd ops
      unfold cutoff delay
      omega
    exact ((x.align a1).read i (by omega)).trans (z.read i (by omega)).symm
  intro hi
  rw [seed,initial,pull_high _ _ _ _ (by omega),source,if_neg (by omega)]

theorem physical (ops : List Op) (a b : Bool) (i : Nat) :
    run (seed ops a b) (delay ops+424*i)
      (originAt ops+46-15*↑(pad ops).length-138*↑i)=result (!(a || b)) ops := by
  have u := ((release ops a b).1.send (release ops a b).2 i).2.bit
  rw [←add,frame] at u
  have eq : endpoint (originAt ops) (pad ops).length-562*↑i+45+↑(delay ops+424*i:Nat)=
      originAt ops+46-15*↑(pad ops).length-138*↑i := by unfold endpoint delay;omega
  rwa [eq] at u

end Rule30.Quad.Glider.Courier
