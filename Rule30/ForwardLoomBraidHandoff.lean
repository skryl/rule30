import Rule30.ForwardLoomBraidReconnect

/-! The same left installation works on all four ordinary operand
settings and all four gate-output interventions. The rail is followed
by the usual 155-periodic western background and a blank east. -/
namespace Rule30.ForwardLoom.Braid.Bridge
open Seam Watched.Control

def landing (f : Key) (w : Word) := Rejoin.control (lastRail f) (tape (script w))
def west (f : Key) (w : Word) := Rejoin.control (firstRail f) (landing f w)
def width (w : Word) := 930+310*(w.length+1)
def seed (f : Key) (a b : Bool) (w : Word) := Watched.Control.build (west f w) (record f a b)
def point (f : Key) (a b flip : Bool) (w : Word) := Watched.Control.build (landing f w) (stored f a b flip)
def writer (f : Key) (a b flip : Bool) (w : Word) := machine w (arrived f a b flip)
def code (f : Key) (a b : Bool) := FeedRail.encoding (fun _ => 0) width
  (west f) (fun _ => record f a b)

variable (f : Key) (a b flip : Bool) (w : Word)

theorem fixedWest : Rejoin.Wall (west f w) (width w) := by
  have h : Rejoin.Wall (tape (script w)) (span (script w)) :=
    fixed _ (by rw [Rejoin.size];omega)
  have e := h.extend (by rw [span,Rejoin.size];omega) (lastRail f)
  have v := e.extend (by rw [lastSize];omega) (firstRail f)
  rw [lastSize,firstSize,span,Rejoin.size] at v
  rw [width,show 930+310*(w.length+1)=31*6+(31*24+31*(20*(w.length+1)/2)) by omega]
  exact v

theorem installed : (code f a b).row w=seed f a b w := by
  have e := FeedRail.encoded (fun _ => 0) width (west f) (fun _ => record f a b) w (fixedWest _ _)
  rw [code,e]
  funext i
  rw [FeedRail.shift]
  change seed f a b w (i-0)=seed f a b w i
  rw [Int.sub_zero]

theorem blank (j : Int) (h : 31<j) : seed f a b w j=false := by
  obtain ⟨k,rfl⟩ : ∃k : Nat,j=1+↑k := ⟨(j-1).toNat,by omega⟩
  rw [seed,right]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small f a b)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem pins (j : Int) : seed f a b w j=
    if j=31 then a else if j=23 then b else seed f false false w j := by
  by_cases u : 31<j
  · rw [blank _ _ _ _ _ u,blank _ _ _ _ _ u,if_neg (by omega),if_neg (by omega)]
  by_cases l : j≤0
  · rw [if_neg (by omega),if_neg (by omega),seed,seed,Watched.Control.build,Watched.Control.build,if_pos l,if_pos l]
  obtain ⟨k,rfl⟩ : ∃k : Nat,j=1+↑k := ⟨(j-1).toNat,by omega⟩
  rw [seed,seed,right,right]
  have e := initialCells f a b ⟨k,by omega⟩
  simp only at e
  rw [e]
  simp only [show (1+↑k:Int)=31 ↔ k=30 by omega,show (1+↑k:Int)=23 ↔ k=22 by omega]

theorem before : Recall.Travel (seed f a b w) 12 (point f a b false w) := by
  have e := Rejoin.route (launch f a b) (landing f w)
  rw [firstSize] at e
  exact e

theorem after : Recall.Travel (point f a b flip w) 48 (writer f a b flip w) := by
  have e := Rejoin.route (contact f a b flip) (tape (script w))
  rw [lastSize] at e
  exact e

theorem handoff : Recall.Travel (seed f a b w) 60 (writer f a b false w) :=
  (before f a b w).join (after f a b false w)

theorem answer : point f a b flip w 21=result f a b flip := by
  rw [point,show (21:Int)=1+↑(20:Nat) by decide,right]
  exact (port f a b flip).1

theorem switch :
    Recall.reverseAt (run (seed f a b w) 12) 20=point f a b true w := by
  rw [(before f a b w).eq,point,point,Recall.change]
  rfl

theorem physical : run (seed f a b w) 12 21=evaluate f a b := by
  rw [(before f a b w).eq,answer,result,Bool.xor_false]

end Rule30.ForwardLoom.Braid.Bridge
