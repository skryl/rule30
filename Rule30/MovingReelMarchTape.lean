import Rule30.MovingReelMarchLogic

/-!
The program may be finite or infinite. Each western column uses
only a finite prefix of it. On an end symbol the remaining field
is one fixed phase of the Flare wall.
-/
namespace Rule30.MovingReel.March.Logic
open Center.Reverse (word)
open Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Pulse (prev)

abbrev Program := Nat → Option Op
def rest (p : Program) : Program := fun i=>p (i+1)
def ctrl (p : Program) := (p 0).getD .copy
def Active (p : Program) := p 0≠none
def stop (j : Int) := bit (252+j)

def pair (p : Program) : Nat → Nat × Nat
  | 0 => ((ctrl p).left,(ctrl p).low)
  | i+1 =>
    let v := pair p i
    let last := if rest p 0=none then stop (site i+13)
                else if i<13 then (ctrl (rest p)).arm.testBit (12-i)
                else (pair (rest p) (i-13)).1.testBit 0
    (prev 26 last v.1 v.2,v.1)
termination_by i=>i

def field (p : Program) (j : Int) :=
  if p 0=none then stop j
  else if -13≤j then (ctrl p).arm.testBit (j+13).toNat
  else (pair p (-14-j).toNat).1.testBit 0

def cell (p : Program) (i t : Nat) :=
  if t<26 then (pair p i).1.testBit t else field (rest p) (site i+13)

def West (z : Row) (p : Program) := ∀j<0,z j=field p j

structure Along (z : Row) (p : Program) (r : Form) (t : Nat) : Prop where
  left : ∀i,z (site i)=cell p i t
  path : Path z (ctrl p) r t

structure Ready (z : Row) (p : Program) (r : Form) : Prop where
  west : West z p
  token : word z 0 7=r.bits

variable {p : Program} {z : Row} {r : Form} {t : Nat}

theorem header (h : West z p) (l : Active p) : word z (-13) 13=(ctrl p).arm := by
  let w : Row := fun i=>(ctrl p).arm.testBit (i+13).toNat
  have a : word z (-13) 13=word w (-13) 13 := by
    apply Center.words_equal
    intro i f
    rw [h _ (by omega),field,if_neg l,if_pos (by omega)]
  rw [a]
  dsimp only [w]
  cases ctrl p <;> decide +kernel

theorem back (p : Program) (i : Nat) :
    pair p (i+1)=(prev 26 (field (rest p) (site i+13)) (pair p i).1 (pair p i).2,(pair p i).1) := by
  rw [pair,field]
  by_cases f : rest p 0=none
  · simp only [if_pos f]
  rw [if_neg f,if_neg f]
  by_cases h : i<13
  · rw [if_pos h,if_pos (by unfold site;omega),
      show (site i+13+13).toNat=12-i by unfold site;omega]
  rw [if_neg h,if_neg (by unfold site;omega),
    show (-14-(site i+13)).toNat=i-13 by unfold site;omega]

theorem past (i : Nat) (h : t<26) :
    cell p (i+1) t=((cell p i t || (pair p i).2.testBit t) ^^ cell p i (t+1)) := by
  have f : (((pair p i).1 >>> 1) % 2^25 |||
        (if field (rest p) (site i+13) then 2^25 else 0)).testBit t=cell p i (t+1) := by
    rw [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Sieve.cap,cell,Nat.add_comm 1]
    by_cases l : t+1<26
    · rw [if_pos l,decide_eq_true (by omega : t<25),
        decide_eq_false (by omega : ¬25=t)];simp
    rw [if_neg l,decide_eq_false (by omega : ¬t<25),decide_eq_true (by omega : 25=t)];simp
  rw [cell,if_pos h,back]
  dsimp only
  rw [prev,Nat.testBit_xor,show 26-1=25 by decide,f,Nat.testBit_or]
  simp only [cell,if_pos h]

theorem Along.next (a : Along z p r t) (h : t<26) : Along (step z) p r (t+1) := by
  refine ⟨?_,a.path.next ?_⟩
  · intro i
    have g : (cell p i t || z (site i+1))=(cell p i t || (pair p i).2.testBit t) := by
      cases i with
      | zero =>
        rw [cell,if_pos h,pair,show site 0+1= -13 by decide]
        rcases a.path.boundary h with f|f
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

theorem Ready.along (a : Ready z p r) (on : Active p) (l : t≤26) : Along (run z t) p r t := by
  induction t with
  | zero =>
    refine ⟨fun i=>?_,initial (header a.west on) a.token⟩
    rw [run,a.west _ (by unfold site;omega),field,if_neg on,if_neg (by unfold site;omega),
      show (-14-site i).toNat=i by unfold site;omega,cell,if_pos (by decide)]
  | succ t ih => exact (ih (by omega)).next (by omega)

theorem Ready.returned (a : Ready z p r) (on : Active p) :
    (∀j< -13,run z 26 j=field (rest p) (j+13)) ∧ word (run z 26) (-13) 7=output ((ctrl p).eval r.bit) := by
  have h := a.along on (Nat.le_refl _)
  refine ⟨?_,h.path.finish⟩
  intro j l
  have g := h.left (-14-j).toNat
  rw [cell,if_neg (by omega),show site (-14-j).toNat=j by unfold site;omega] at g
  exact g

end Rule30.MovingReel.March.Logic
