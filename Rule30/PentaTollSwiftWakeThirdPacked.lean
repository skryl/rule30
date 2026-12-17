import Rule30.PentaTollSwiftWakeCountCausal

/-!
Check the next 842,348 columns in 167 blocks of 5,044.
Each lane is one circular 20-bit word. Working backwards needs no
search for a reset. The bit just before adjacent columns a,b is the
successor bit of b XOR the disjunction of the two present bits.

The extra test on a requires a one in every lane at every step.
That is what makes the reconstruction applicable in the forward
direction to *any* eastern data after the stated settling time.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third.Packed
open ZeroReturn
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4000

def mask := (2^3340-1)/(2^20-1)
def broad (x d : Nat) := x ||| (x >>> d)
def cover (a : Nat) := broad (broad (broad (broad (broad a 1) 2) 4) 8) 4
def rot (b : Nat) := ((b >>> 1) &&& (mask*524287)) ||| ((b &&& mask) <<< 19)

def reverse (a b : Nat) : Nat → Nat × Nat
  | 0 => (a,b)
  | d+1 => if cover a &&& mask = mask then reverse ((a|||b) ^^^ rot b) a d else (0,0)

def cell (a k : Nat) := lane 20 (a >>> (20*k))

def pair (a b k : Nat) : Pair 20 := (cell a k,cell b k)

theorem read (a k t : Nat) : (cell a k).bit t=a.testBit (20*k+t%20) := by
  simp only [cell,lane,Nat.testBit_shiftRight]

theorem heads {k : Nat} (l : k<167) : mask.testBit (20*k)=true := by
  have check : ∀ i : Fin 167,mask.testBit (20*i.val)=true := by decide +kernel
  exact check ⟨k,l⟩

theorem masks {k t : Nat} (l : k<167) (r : t<20) :
    (mask*524287).testBit (20*k+t)=decide (t<19) ∧
    mask.testBit (20*k+t)=decide (t=0) := by
  have check : ∀ i : Fin 167,∀ j : Fin 20,
      (mask*524287).testBit (20*i.val+j.val)=decide (j.val<19) ∧
      mask.testBit (20*i.val+j.val)=decide (j.val=0) := by decide +kernel
  exact check ⟨k,l⟩ ⟨t,r⟩

theorem turn (b k t : Nat) (l : k<167) :
    (cell (rot b) k).bit t=(cell b k).bit (t+1) := by
  rw [read,read,rot,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    (masks l (show t%20<20 by omega)).1,Nat.testBit_shiftLeft]
  by_cases e : t%20=19
  · simp [e,show (t+1)%20=0 by omega,show 19≤20*k+19 by omega,
      Nat.testBit_and,heads l]
  have h : 20*k+t%20-19=20*(k-1)+(t%20+1) ∨ k=0 := by omega
  rcases h with h|h
  · have p := (masks (show k-1<167 by omega) (show t%20+1<20 by omega)).2
    rw [h,Nat.testBit_and,p]
    simp [show t%20<19 by omega,
      show (t+1)%20=t%20+1 by omega,Nat.add_assoc,Nat.add_comm]
  subst k
  simp [show t%20<19 by omega,show ¬19≤t%20 by omega,
    show (t+1)%20=t%20+1 by omega,Nat.add_comm]

theorem preceding (a b k : Nat) (l : k<167) :
    pair ((a|||b) ^^^ rot b) a k=back (pair a b k) := by
  refine Prod.ext (Word.ext fun t => ?_) rfl
  change (cell _ k).bit t=((cell b k).bit (t+1) ^^ ((cell a k).bit t || (cell b k).bit t))
  rw [←turn _ _ _ l,read,read,read,read,Nat.testBit_xor,Nat.testBit_or,Bool.xor_comm]

private theorem broad_off {x i n d : Nat} (f : ∀ r,r<n+d → x.testBit (i+r)=false) :
    ∀ r,r<n → (broad x d).testBit (i+r)=false := by
  intro r l
  rw [broad,Nat.testBit_or,Nat.testBit_shiftRight,Nat.add_comm d,Nat.add_assoc,f _ (by omega),f _ (by omega)]
  rfl

theorem active {a k : Nat} (l : k<167) (p : cover a &&& mask=mask) :
    cell a k≠nil 20 := by
  intro e
  have z (r : Nat) (g : r<20) : a.testBit (20*k+r)=false := by
    have h := read a k r
    rw [e,Nat.mod_eq_of_lt g] at h
    exact h.symm
  have u := broad_off (n:=1) (d:=4) (broad_off (n:=5) (d:=8)
    (broad_off (n:=13) (d:=4) (broad_off (n:=17) (d:=2)
    (broad_off (n:=19) (d:=1) z)))) 0 (by decide)
  have a' := congrArg (fun n : Nat => n.testBit (20*k)) p
  change (cover a).testBit (20*k)=false at u
  simp [Nat.testBit_and,heads l,u] at a'

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third.Packed
