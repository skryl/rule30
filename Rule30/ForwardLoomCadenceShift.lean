import Rule30.ForwardLoomCadenceRate

/-! Reading an existing board farther along its right-moving
frame translates its opening. A multiple of 143 retains the
western phase and gives a common stationary clock at site 2. -/
namespace Rule30.ForwardLoom.Cadence
open Rotor.Front.Pair.Compass.Queue.Flare
open Ruler (frame)
open Center (word_bit)
open Center.Reverse (word short)

def station (T d : Nat) := Focus.station T-d/13
def port (T d : Nat) := Key.tap (station T d)
def miss (t a : Nat) := t+2+26*(a+2)

structure Window (x : Row) (t a : Nat) : Prop where
  openAt : Key.Open (run x t) a true
  far : 10+8*t≤a
  phase : (a+3*t)%11=10

variable {x : Row} {T t a d : Nat}

theorem translated (x : Row) (d t : Nat) (i : Int) :
    run (frame x d) t i=run x (d+t) (i+↑d) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,Rule30.step,ih,ih,ih,Nat.add_succ,run,Rule30.step]
    congr 2 <;> omega

theorem location (r : d+t=T) (p : 143∣d) :
    Key.address (station T d)+↑d=Key.address (Focus.station T) := by
  obtain ⟨m,g⟩ := p
  unfold station Focus.station Key.address gate
  omega

theorem socket (l : d≤T) (p : 143∣d) : port T d+↑d=Spark.probe T := by
  have h := location (t:=T-d) (by omega : d+(T-d)=T) p
  unfold port Spark.probe Key.tap;omega

theorem timing (r : d+t=T) (p : 143∣d) :
    miss t (station T d)+3*d=Spark.miss T := by
  obtain ⟨m,g⟩ := p
  unfold miss station Focus.station Spark.miss
  omega

theorem shifted (h : Spark.Gate x T) (r : d+t=T) (p : 143∣d) :
    Window (frame x d) t (station T d) := by
  have z := location r p
  obtain ⟨m,g⟩ := p
  refine ⟨?_,by unfold station Focus.station;omega,by unfold station Focus.station;omega⟩
  constructor
  · intro i hi
    rw [translated,r,h.1 _ (by omega)]
    congr 1
    omega
  rw [←h.2]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases b : i<17
  · rw [word_bit _ _ b,word_bit _ _ b,translated,r]
    congr 1;omega
  have f := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt b)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) f),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) f)]

theorem retained (r : d+t=T) (p : 143∣d) (x : Row) :
    run (frame x d) t (port T d)=run x T (Spark.probe T) := by
  rw [translated,r,socket (by omega) p]

theorem Window.armed (b : Window x t a) : Armed x (site 0) := by
  have h := b.openAt
  have f := b.far
  have z : Base x (site 0) 47 := Key.exterior h
    (by unfold Key.address gate;omega) b.phase
  obtain ⟨s,j,p,e⟩ := Key.displacement h
  have l : -11≤Key.correction j := by unfold Key.correction;repeat' first | split | omega
  rw [show Key.correction (Key.index true)=0 from rfl] at e
  have far : 13≤s := by unfold Key.address gate at e;omega
  have v (i : Int) (hi : i<13) : x i=bit (47+(i-site 0)) := by
    rw [p.1 _ (by omega),same (i:=Key.phase j+(i-s)) (j:=Key.phase j+(i-143-s)) (by omega),
      ←p.1 (i-143) (by omega),z _ (by unfold site;omega)]
    exact same (by omega)
  refine ⟨z,?_⟩
  change Center.Reverse.word x 9 4 = 8
  rw [word,word,word,word,word,v _ (by decide),v _ (by decide),v _ (by decide),v _ (by decide)]
  decide

end Rule30.ForwardLoom.Cadence
