import Rule30.QuickWaveTable

/-!
A finite initial change is placed in the period-fifteen background.
An exact initial calculation can certify that it enters the recurring
front, even with completely arbitrary data after the protected prefix.
-/
namespace Rule30.Quick.Seven
open Rule30.Rotor.Front

def signal (z : Nat) (i : Int) := if i<0 then false else z.testBit i.toNat
def launch (k z : Nat) : Row := fun i => base 0 i ^^ signal z (i-↑k)

def fill : Nat → Nat
  | 0 => 0
  | b+1 => tile 0 ||| (fill b <<< 15)

theorem fill_bit (b i : Nat) (hi : i<15*b) :
    (fill b).testBit i=base 0 i := by
  induction b generalizing i with
  | zero => omega
  | succ b ih =>
    rw [fill,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases a : i<15
    · rw [decide_eq_false (by omega : ¬15≤i),Bool.false_and,Bool.or_false,
        base,show ((↑i:Int)%15).toNat=i by omega]
    have z : (tile 0).testBit i=false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (show tile 0<2^15 by decide)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [z,Bool.false_or,decide_eq_true (by omega : 15≤i),Bool.true_and,ih _ (by omega),
      base,base,show (↑(i-15:Nat):Int)%15=(↑i:Int)%15 by omega]

def start (r z : Nat) := fill (2*r+8) ^^^ (z <<< (15*r))
def sweep (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => Watched.tick (base t (-1)) (sweep x t)

def reach (r n : Nat) := 15*(n+1)+15*(2*r+8)
def offset (r n : Nat) := 15*(n+1)+15*r
def Loaded (x : Row) (r n z : Nat) :=
  ∀ i<(↑(reach r n):Int), x i=launch (offset r n) z i

variable {x : Row} {r n z : Nat}

theorem Loaded.earlier (l : Loaded x r n z) (t : Nat) (i : Int) (hi : i+↑t<↑(offset r n)) :
    run x t i=base t i := by
  rw [←advance t]
  apply light_cone
  intro j _ u
  rw [l j (by unfold reach;unfold offset at hi;omega),launch,signal,if_pos (by omega),
    Bool.xor_false]

theorem Loaded.initial (l : Loaded x r n z) :
    Fits x (↑(15*(n+1):Nat)) (15*(2*r+8)) (start r z) := by
  intro i hi
  rw [l _ (by unfold reach;omega),launch,shift _ _ _ (by omega),start,Nat.testBit_xor,
    fill_bit _ i hi,Nat.testBit_shiftLeft,signal]
  by_cases a : 15*r≤i
  · rw [decide_eq_true a,Bool.true_and,if_neg (by unfold offset;omega),
      show (↑(15*(n+1):Nat)+↑i-↑(offset r n):Int).toNat=i-15*r by unfold offset;omega]
  rw [decide_eq_false a,Bool.false_and,if_pos (by unfold offset;omega)]

private theorem forward {j : Int} {m y : Nat} {c : Bool}
    (a : Fits x j (m+1) y) (b : x (j-1)=c) :
    Fits (step x) j m (Watched.tick c y) := by
  intro i hi
  cases i with
  | zero =>
    have u := a 0 (by omega)
    have v := a 1 (by omega)
    rw [Int.natCast_zero,Int.add_zero] at u
    rw [Int.natCast_one] at v
    rw [Int.natCast_zero,Int.add_zero,step,b,u,v,Watched.tick_zero]
  | succ i =>
    rw [step,show j+↑(i+1:Nat)-1=j+↑i by omega,show j+↑(i+1:Nat)+1=j+↑(i+2:Nat) by omega,
      a i (by omega),a (i+1) (by omega),a (i+2) (by omega),Watched.tick_next]

theorem Loaded.window (l : Loaded x r n z) (t : Nat) (ht : t≤15*r) :
    Fits (run x t) (↑(15*(n+1):Nat)) (15*(2*r+8)-t) (sweep (start r z) t) := by
  induction t with
  | zero => exact l.initial
  | succ t ih =>
    rw [run,sweep]
    apply forward
    · rw [show 15*(2*r+8)-(t+1)+1=15*(2*r+8)-t by omega]
      exact ih (by omega)
    rw [l.earlier _ _ (by unfold offset;omega),
      show (↑(15*(n+1):Nat):Int)-1=↑(15*(n+1):Nat)+(-1) by omega,shift _ _ _ (by omega)]

private theorem crop {j : Int} {m y : Nat} (a : Fits x j m y) (d k : Nat) (b : d+k≤m) :
    Fits x (j+↑d) k ((y >>> d)%2^k) := by
  intro i hi
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,Nat.testBit_shiftRight,
    show j+↑d+↑i=j+↑(d+i:Nat) by omega,a _ (by omega)]

abbrev Launch (r z t p a : Nat) :=
  t≤15*r ∧ t%7=0 ∧ p≤r ∧
  let y := sweep (start r z) t
  y%2^(15*p)=fill p ∧ (y >>> (15*p))%2^47=strip0.bits ∧
    a<strip0.guard.count ∧ (y >>> (15*p+47))%2^11=strip0.guard.word a

theorem Loaded.enters (l : Loaded x r n z) {t p a : Nat} (u : Launch r z t p a) :
    Seen strip0 (run x t) (15*(↑(n+p+2:Nat):Int)-15) 0 := by
  obtain ⟨ht,ph,le,e,w,idx,val⟩ := u
  have h := l.window t ht
  let j : Int := 15*(↑(n+p+2:Nat):Int)-15
  have low := crop h 0 (15*p) (by omega)
  rw [Nat.shiftRight_zero,e,Int.natCast_zero,Int.add_zero] at low
  have mid := crop h (15*p) 47 (by omega)
  rw [w,show (↑(15*(n+1):Nat):Int)+↑(15*p:Nat)=j by unfold j;omega] at mid
  have high := crop h (15*p+47) 11 (by omega)
  rw [val,show (↑(15*(n+1):Nat):Int)+↑(15*p+47:Nat)=j+↑strip0.size by
    change _=j+↑(47:Nat);unfold j;omega] at high
  refine ⟨by omega,?_,mid,⟨a,idx,high⟩⟩
  intro i hi
  by_cases neg : i<↑(15*(n+1):Nat)
  · rw [l.earlier _ _ (by unfold offset;omega),base,base,ph]
  obtain ⟨d,rfl⟩ : ∃ d : Nat,i=↑(15*(n+1):Nat)+↑d :=
    ⟨(i-↑(15*(n+1):Nat)).toNat,by omega⟩
  rw [low _ (by omega),fill_bit _ _ (by omega),shift _ _ _ (by omega)]

theorem Loaded.first (l : Loaded x r n z) {t p a : Nat} (u : Launch r z t p a) :
    First x (t+(20+70*(n+p+2))) := by
  apply (arrival _ (l.enters u)).extend
  intro d hd q
  have := u.1
  rw [Watched.alarm_iff,l.earlier _ _ (by unfold offset;omega),
    l.earlier _ _ (by unfold offset;omega)] at q
  exact quiet d ((Watched.alarm_iff _).mpr q)

end Rule30.Quick.Seven
