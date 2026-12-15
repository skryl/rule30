import Rule30.ForwardLoomMemoryWave

/-! Place the memory cell on the original Relay return path. Every
earlier round sees the same high data site. The late write changes
the immediately adjacent cell. -/
namespace Rule30.ForwardLoom.Memory
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (depth tape)
open Center (word_bit)
open Center.Reverse (word short)

def raw (m : Nat) (b : Bool) := Relay.code.row (tape m b)
def index (m : Nat) := 19*depth m-11
def point (m : Nat) := 11*index m
def expiry (m : Nat) := point m+311
def initial (m : Nat) (b : Bool) := Valve.join (raw m b) (expiry m)

theorem total (m : Nat) : point m+326=205+209*depth m := by
  dsimp [point,index,depth]
  omega

theorem top (m : Nat) (b : Bool) : Armed (raw m b) (site 22) := by
  have a := (Relay.boundary m b (u:=0) (by omega)).1
  have z : (depth m-0)%3=0 := by dsimp [depth];omega
  simp only [Rim.offset,Rim.phase,z,if_true] at a
  have p (i : Int) (hi : i<site 22+4) : raw m b i=bit (47+(i-site 22)) := by
    rw [raw,←show run (Relay.code.row (tape m b)) 0=Relay.code.row (tape m b) from rfl,
      a _ (by dsimp [Back.ahead,site,depth] at *;omega)]
    apply same
    dsimp [Back.ahead,site,depth]
    omega
  constructor
  · exact fun i hi => p _ (by omega)
  simp only [word]
  repeat rw [p _ (by omega)]
  decide

theorem marked (m : Nat) :
    Narrow (run (raw m true) (point m-1)) 29 ∧ Narrow (run (raw m true) (point m)) 30 := by
  obtain ⟨k,g,r⟩ := ((top m true).exact _).mp (Relay.firstHit m)
  have h := (top m true).start g
  have e := total m
  dsimp [flightTime] at r
  rw [show point m-1=11*k+(234+29) by omega,show point m=11*k+(234+30) by omega,
    run_add _ (11*k) (234+29),run_add _ (11*k) (234+30)]
  exact ⟨path h (by decide : 29≤30),path h (by decide : 30≤30)⟩

variable {x : Row} {m j s : Nat} {b : Bool}

theorem earlier (h : Armed x (site 22)) (t : Nat)
    (g : ∀ u<t+331, ¬lit (run x u)) (i : Int) (hi : i≤165) :
    run x t i=bit (38+39*↑t+i) := by
  by_cases p : ∀ k≤t/11, ¬release x (site 22) k
  · have y := ((h.hold p).prefix (t%11) (by omega)).1
    rw [←run_add,show 11*(t/11)+t%11=t by omega] at y
    rw [y i (by dsimp [site];omega)]
    apply same
    dsimp [site]
    omega
  have z : ∃ k, k≤t/11 ∧ release x (site 22) k := by
    apply Classical.byContradiction
    intro no
    exact p (fun k a r => no ⟨k,a,r⟩)
  obtain ⟨k,c,v⟩ := z
  obtain ⟨q,f⟩ := earliest ⟨_,v⟩
  have a : q≤k := Nat.le_of_not_lt (fun u => f.2 _ u v)
  have rem : t+331≤11*q+flightTime 22 :=
    Nat.le_of_not_lt (fun u => g _ u (h.report f).1)
  have y := ((h.start f).run (t-11*q)).1
  rw [←run_add,show 11*q+(t-11*q)=t by omega] at y
  rw [y _ (by dsimp [center,site];dsimp [flightTime] at rem;omega)]
  apply same
  dsimp [site,phase,center]
  omega

theorem noReport (m : Nat) (b : Bool) (s : Nat)
    (e : b=false ∨ s<point m+326) : ¬lit (run (raw m b) s) := by
  cases b
  · exact fun f => Relay.suppressed m ⟨_,(Prefix.fires _).mpr f⟩
  exact (Relay.firstHit m).2 s (by have := total m;simp only [Bool.true_eq_false,false_or] at e;omega)

theorem repeated (m : Nat) (b : Bool) (j : Nat)
    (e : b=false ∨ j<index m) : Loaded (run (raw m b) (11*j)) 11 false := by
  have p (i : Int) (hi : i≤165) :
      run (raw m b) (11*j) i=bit (47+(i-site 11)) := by
    rw [earlier (top m b) _ (fun u hu =>
      noReport m b u (e.imp_right (fun _ => by dsimp [point];omega))) _ hi]
    apply same
    dsimp [site]
    omega
  constructor
  · exact fun i hi => p _ (by dsimp [site] at hi;omega)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases c : i<14
  · rw [word_bit _ _ c,p _ (by dsimp [site];omega),
       show 47+(site 11+↑i-site 11)=47+↑i by omega]
    have f : ∀ j : Fin 14, bit (47+↑j.val)=(value false).testBit j.val := by decide
    exact f ⟨i,c⟩
  have u := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 14≤i by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) u),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : value false<2^14) u)]

end Rule30.ForwardLoom.Memory
