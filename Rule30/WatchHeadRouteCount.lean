import Rule30.WatchHeadRouteSwitch

/-!
The deeper record is the first address of an unbounded counter.
In a common time interval a stored decision selects one or two
increments. The address map and decoding incorporate the starting
level, which depends on the two physical control bits. Those controls
recur unchanged on each gate period.
-/
namespace Rule30.HeadRoute
open Ruler (frame add)
open HeadContact (probe write Reaches Stops reaches_iff)

variable (a b : Bool) (i : Nat)

def code (n : Nat) :=
  (train a b).phase (2^level a b i*(n+1))

def count (x : Row) (w : Nat) :=
  ((train a b).count x (level a b i+w)/2^level a b i+(2^w-1))%2^w

def slot (j : Nat) := (train a b).distance (level a b i+j)

theorem firstSlot : slot a b i 0=depth a b i := length _ _ _

theorem deeper (j k : Nat) (p : j<k) : slot a b i j<slot a b i k :=
  (train a b).increasing (by omega)

theorem ready (n : Nat) : Ready a b i (code a b i n) :=
  (train a b).armed _ _

theorem commands (n : Nat) :
    code a b i n 0=true ∧ code a b i n 1=a ∧ code a b i n 2=b :=
  (ready a b i n).loaded.controls

theorem decode (n w : Nat) : count a b i (code a b i n) w=n%2^w := by
  rw [count,code,HeadContact.Train.decode,Nat.pow_add,Nat.mul_mod_mul_left,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),Nat.mod_add_mod]
  have := Nat.two_pow_pos w
  rw [show n+1+(2^w-1)=n+2^w by omega,Nat.add_mod_right]

theorem duration : period a b i=2*2^level a b i := (time _ _ _).symm

theorem seed (n : Nat) :
    code a b i n=frame (command a b) (period a b i*(n+1)) := by
  rw [duration,Nat.mul_assoc]
  rfl

/-- A finite initial patch on two blank exteriors. -/
theorem finite (n : Nat) (k : Int)
    (out : k< -2*↑(period a b i*(n+1):Nat) ∨ 2<k) :
    code a b i n k=false := by
  rw [seed,frame]
  rcases out with u|v
  · exact ((train a b).start.after _).2 _ (by rw [show (train a b).site=0 by rfl];omega)
  have h := Cascade.ahead (command a b) 2
    (fun j p => (fields a b).2.2.2 j (.inr p)) (period a b i*(n+1)) (2-k) (by omega)
  rwa [Cascade.frame,show 2+↑(period a b i*(n+1):Nat)-(2-k)=k+↑(period a b i*(n+1):Nat)
    by omega] at h

theorem increment (n : Nat) :
    frame (code a b i n) (period a b i)=code a b i (n+1) := by
  rw [seed,seed,←add,Nat.mul_succ (period a b i) (n+1)]

/-- The raw bit at the early gate output determines how many
complete visits to the deeper memory occur in two gate periods. -/
theorem controlled (n : Nat) :
    let x := code a b i n
    let w := frame x (writeAt (gap i)) (ray i)
    w=(x 1 && x 2) ∧
    frame x (2*spacing i)=code a b i (n+(if w then 1 else 2)) := by
  have r := (ready a b i n).branch.1
  obtain ⟨_,u,v⟩ := commands a b i n
  dsimp only
  rw [u,v,r]
  refine ⟨rfl,?_⟩
  cases p : (a && b)
  · have e : period a b i=spacing i := by rw [period,p];rfl
    rw [Nat.two_mul,add,←e,increment,increment]
    rfl
  have e : period a b i=2*spacing i := by rw [period,p];rfl
  rw [←e,increment];rfl

theorem carry (n : Nat) :
    let x := code a b i n
    ∃ j, Stops x 0 (slot a b i j) ∧
      (∀ r, Reaches x 0 (slot a b i r) ↔ r≤j) ∧
      (∀ r≤j, probe x 0 (slot a b i r)=decide (r=j) ∧
        write x 0 (slot a b i r)=(!decide (r=j))) ∧
      n%2^(j+1)=2^j-1 ∧ (n+1)%2^(j+1)=2^j ∧
      n/2^(j+1)=(n+1)/2^(j+1) := by
  obtain ⟨j,m,e⟩ := Ruler.decompose (n+1) (by omega)
  obtain ⟨r,u,v,w⟩ := HeadContact.split e
  have stop : Stops (code a b i n) 0 (slot a b i j) := by
    rw [code,e,←Nat.mul_assoc,←Nat.pow_add]
    exact (train a b).stop _ _
  have pos (s : Nat) : 0<slot a b i s :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) ((train a b).bounds _).1
  have reach (s : Nat) : Reaches (code a b i n) 0 (slot a b i s) ↔ s≤j := by
    constructor
    · intro h
      by_cases q : j<s
      · have z := h _ (pos j) (deeper _ _ _ _ _ q)
        rw [stop.2] at z
        contradiction
      omega
    intro p d l g
    by_cases f : s=j
    · exact stop.1 d l (by rwa [←f])
    have k := deeper a b i s j (by omega)
    exact stop.1 d l (by omega)
  refine ⟨j,stop,reach,?_,r,u,v.trans w.symm⟩
  intro s l
  have bit : probe (code a b i n) 0 (slot a b i s)=decide (s=j) := by
    by_cases q : s=j
    · rw [q,stop.2];simp
    rw [decide_eq_false q]
    exact stop.1 _ (pos s) (deeper _ _ _ _ _ (by omega))
  have h := (commands a b i n).1
  have g := (reaches_iff h).1 ((reach s).2 l)
  refine ⟨bit,?_⟩
  rw [←bit,g.read h (pos s)]
  exact g.complement h (pos s)

end Rule30.HeadRoute
