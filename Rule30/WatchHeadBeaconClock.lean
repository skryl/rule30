import Rule30.WatchHeadBeaconBus

/-!
Pick the first power-of-two strobe of the form 32·16^k
that restores the whole active header and the following four
zero rays. It is also a complete return of the left copy.
The period-fifteen instruction bank keeps its original phases.
-/
namespace Rule30.HeadBeacon
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame)
open HeadRom (Deck)

def model (z : Word) := mount z (HeadEmitter.model false)
def seed (z : Word) (d : Deck) := mount z (HeadEmitter.seed false d)

theorem top (z : Word) (x : Row) (t : Nat) (j : Int) (a : -4≤j) :
    frame (mount z x) t j=frame x t j := by
  apply Ruler.same (a:=-4) _ _ _ a
  intro i h
  rw [mount,if_neg (by omega)]

theorem upper (z : Word) (d : Deck) (t : Nat) (j : Int) (a : 0≤j) :
    frame (seed z d) t j=frame (HeadRom.seed d) t j := by
  rw [seed,top _ _ _ _ (by omega),HeadEmitter.upper _ _ _ _ a]

theorem lower (z : Word) (d : Deck) (t : Nat) (j : Int) (a : j≤0) :
    frame (seed z d) t j=frame (model z) t j := by
  induction t generalizing j with
  | zero =>
    rw [seed,model,Ruler.origin,Ruler.origin,mount,mount]
    split
    · rfl
    change HeadEmitter.seed false d j=HeadEmitter.model false j
    simpa only [Ruler.origin] using HeadEmitter.lower false d 0 j a
  | succ t ih =>
    by_cases h : -4≤j
    · rw [seed,model,top _ _ _ _ h,top _ _ _ _ h,HeadEmitter.lower _ _ _ _ a]
    rw [HeadPilot.tick,HeadPilot.tick,ih _ a,ih _ (by omega),ih _ (by omega)]

theorem alternating (z : Word) (t : Nat) (j : Int) (a : 0≤j) :
    frame (model z) t j=decide ((j+↑t)%2=0) := by
  rw [model,top _ _ _ _ (by omega),HeadEmitter.exterior _ _ _ a,HeadPilot.alternating _ _ a]

def pace (k : Nat) := 32*16^k

theorem power (k : Nat) : pace k=2^(4*k+5) := by
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_comm]
  rfl

theorem parity (k : Nat) : pace k%2=0 := by unfold pace;omega

theorem samePhase (k : Nat) : pace k%30=2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pace,Nat.pow_succ,←Nat.mul_assoc]
    unfold pace at ih
    omega

def width (z : Word) := gap z.length+4

def valid (z : Word) (k : Nat) :=
  decide (order z.length<4*k+5) && (List.range (width z)).all fun i =>
    frame (model z) (pace k) (-1-↑i)==model z (-1-↑i)

theorem sufficient (z : Word) : valid z (width z)=true := by
  have bound : order z.length < 2^order z.length := Nat.lt_two_pow_self
  rw [valid,Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true]
  refine ⟨by unfold width gap half;omega,?_⟩
  intro i a
  rw [List.mem_range] at a
  have high (j : Int) (h : j<0) :
      Cascade.frame (model z) (-1) (0+2) j=Cascade.frame (model z) (-1) 0 j := by
    have g : frame (model z) 2 (-1-j)=frame (model z) 0 (-1-j) := by
      rw [alternating _ _ _ (by omega),alternating _ _ _ (by omega),
        Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
      omega
    rw [Cascade.frame,Cascade.frame,show (-1:Int)+↑(0+2:Nat)-j= -1-j+↑(2:Nat) by omega,
      show (-1:Int)+↑(0:Nat)-j= -1-j+↑(0:Nat) by omega]
    exact g
  have u := Cascade.repeat_from_tail (model z) (-1) 0 2 high (4*width z+4) 0 i (by omega)
  have e : pace (width z)=2*2^(4*width z+4) := by rw [power,Nat.pow_succ,Nat.mul_comm]
  rw [Nat.zero_add,Nat.zero_add,←e,Cascade.frame,Cascade.frame,
    show (-1:Int)+↑(pace (width z))-↑i= -1-↑i+↑(pace (width z)) by omega,
    show (-1:Int)+↑(0:Nat)-↑i= -1-↑i by omega,run] at u
  rw [beq_iff_eq]
  exact u

def seek (z : Word) : Nat → Nat
  | 0 => 0
  | k+1 => if valid z (seek z k) then seek z k else k+1

def index (z : Word) := seek z (width z)
def period (z : Word) := pace (index z)

theorem found (z : Word) : valid z (index z)=true := by
  have g (k : Nat) : valid z (seek z k)=true ∨ seek z k=k := by
    cases k with
    | zero => exact .inr rfl
    | succ k =>
      rw [seek]
      split
      · exact .inl (by assumption)
      exact .inr rfl
  rcases g (width z) with a|a
  · exact a
  rw [index,a,sufficient]

theorem padded (z : Word) : order z.length<4*index z+5 := by
  have a := found z
  rw [valid,Bool.and_eq_true,decide_eq_true_iff] at a
  exact a.1

theorem fullPeriod (z : Word) : 2^z.length ∣ period z := by
  rw [period,power]
  exact Nat.pow_dvd_pow _ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_lt (padded z)))

theorem returned (z : Word) (j : Int) (a : -↑(width z)≤j) :
    frame (model z) (period z) j=model z j := by
  by_cases l : j<0
  · have h := found z
    simp only [valid,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at h
    have f := h.2 (-1-j).toNat (by omega)
    rw [show (-1:Int)-↑(-1-j).toNat=j by omega] at f
    exact f
  have e := parity (index z)
  rw [period,alternating _ _ _ (by omega)]
  conv => rhs;rw [←Ruler.origin (model z),alternating _ _ _ (by omega)]
  rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
  omega

end Rule30.HeadBeacon
