import Rule30.MovingReelMarch

/-!
The western tape reproduces itself translated by 13 cells after
26 ticks. Its definition uses only previously computed columns.
-/
namespace Rule30.MovingReel.March
open Center.Reverse (word)
open Pulse (prev)

def site (i : Nat) : Int := -14-↑i

def pair : Nat → Nat × Nat
  | 0 => (west,east)
  | i+1 =>
    let p := pair i
    let last := if i<13 then head.testBit (12-i) else (pair (i-13)).1.testBit 0
    (prev 26 last p.1 p.2,p.1)
termination_by i=>i

def field (j : Int) :=
  if -13≤j then head.testBit (j+13).toNat else (pair (-14-j).toNat).1.testBit 0

def cell (i t : Nat) :=
  if t<26 then (pair i).1.testBit t else field (site i+13)

def West (z : Row) := ∀j<0,z j=field j

structure Along (z : Row) (b : Bool) (t : Nat) : Prop where
  left : ∀i,z (site i)=cell i t
  strip : Strip z b t

structure Live (z : Row) (b : Bool) : Prop where
  west : West z
  token : Token z b

variable {z : Row} {b : Bool} {t : Nat}

theorem top (h : West z) : word z (-13) 13=head := by
  rw [Center.words_equal (y:=field) (b:= -13) (fun i _=>h _ (by omega))]
  decide +kernel

theorem back (i : Nat) :
    pair (i+1)=(prev 26 (field (site i+13)) (pair i).1 (pair i).2,(pair i).1) := by
  rw [pair,field]
  by_cases h : i<13
  · rw [if_pos h,if_pos (by unfold site;omega),
      show (site i+13+13).toNat=12-i by unfold site;omega]
  rw [if_neg h,if_neg (by unfold site;omega),
    show (-14-(site i+13)).toNat=i-13 by unfold site;omega]

theorem past (i : Nat) (h : t<26) :
    cell (i+1) t=((cell i t || (pair i).2.testBit t) ^^ cell i (t+1)) := by
  have f : (((pair i).1 >>> 1) % 2^25 |||
        (if field (site i+13) then 2^25 else 0)).testBit t=cell i (t+1) := by
    rw [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Sieve.cap,cell,Nat.add_comm 1]
    by_cases l : t+1<26
    · rw [if_pos l,decide_eq_true (by omega : t<25),
        decide_eq_false (by omega : ¬25=t)];simp
    rw [if_neg l,decide_eq_false (by omega : ¬t<25),decide_eq_true (by omega : 25=t)];simp
  rw [cell,if_pos h,back]
  dsimp only
  rw [prev,Nat.testBit_xor,show 26-1=25 by decide,f,Nat.testBit_or]
  simp only [cell,if_pos h]

theorem Along.next (a : Along z b t) (h : t<26) : Along (step z) b (t+1) := by
  refine ⟨?_,a.strip.next ?_⟩
  · intro i
    have g : (cell i t || z (site i+1))=(cell i t || (pair i).2.testBit t) := by
      cases i with
      | zero =>
        rw [cell,if_pos h,pair,show site 0+1= -13 by decide]
        rcases a.strip.boundary h with f|f
        · dsimp only;rw [f,Bool.true_or,Bool.true_or]
        rw [f]
      | succ i =>
        rw [show site (i+1)+1=site i by unfold site;omega,a.left,back]
        dsimp only
        rw [cell,cell,if_pos h,if_pos h,back]
    rw [step,show site i-1=site (i+1) by unfold site;omega,a.left,a.left,
      localRule,g,past i h]
    exact (by decide : ∀a b : Bool,(a ^^ b ^^ a)=b) _ _
  rw [←show site 0= -14 by decide,a.left,cell,if_pos h,pair]

theorem Live.along (a : Live z b) (l : t≤26) : Along (run z t) b t := by
  induction t with
  | zero =>
    refine ⟨fun i=>?_,begin (top a.west) a.token⟩
    rw [run,a.west _ (by unfold site;omega),field,if_neg (by unfold site;omega),
      show (-14-site i).toNat=i by unfold site;omega,cell,if_pos (by decide)]
  | succ t ih => exact (ih (by omega)).next (by omega)

theorem Live.returned (a : Live z b) :
    (∀j< -13,run z 26 j=field (j+13)) ∧ word (run z 26) (-13) 7=output b := by
  have h := a.along (Nat.le_refl _)
  refine ⟨?_,h.strip.finish⟩
  intro j l
  have g := h.left (-14-j).toNat
  rw [cell,if_neg (by omega),show site (-14-j).toNat=j by unfold site;omega] at g
  exact g

end Rule30.MovingReel.March
