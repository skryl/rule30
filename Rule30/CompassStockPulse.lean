import Rule30.CompassRibbon

/-!
A single raw control cell in the periodic stock launches a right-going
signal. No launcher, modified tail, or data-dependent timing is needed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ribbon
open Ruler

def spark (d : Int) : Row := fun j => if j=d then true else stock 0 j

private def sample (i : Nat) :=
  if i=5 then true else bit (79+i)

theorem spark.launch (d : Int) (phase : (95+d)%101=84) :
    Lane .right (frame (spark d) 1) 1 (d-5) := by
  refine ⟨?_,⟨?_,0,by decide,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩,?_⟩
  · change (95+(d-5)+11*↑(1:Nat))%101=90
    omega
  · intro i hi
    change i<5 at hi
    change frame (spark d) 1 (d-5+i)=(17:Nat).testBit i
    have table (i : Fin 5) :
        (sample i.val ^^ (sample (i.val+1) || sample (i.val+2)))=(17:Nat).testBit i.val := by
      decide +revert +kernel
    have a (k : Nat) : spark d (d-5+k)=sample k := by
      unfold spark sample
      by_cases e : k=5
      · rw [if_pos (by omega),if_pos e]
      rw [if_neg (by omega),if_neg e]
      apply bit.same
      omega
    rw [Rotor.tick,show d-5+↑i+1=d-5+↑(i+1:Nat) by omega,
      show d-5+↑i+2=d-5+↑(i+2:Nat) by omega,a,a,a]
    exact table ⟨i,hi⟩
  intro j hj
  rw [Rotor.tick,stock.next]
  simp [spark,show j≠d by omega,show j+1≠d by omega,show j+2≠d by omega]

def reach (k : Nat) : Int := 4+9*k

def single (k : Nat) (b : Bool) : Row :=
  fun j => if j=reach k then b else bed 0 j

variable {k : Nat}

theorem single.blank (sync : (10*k+2)%101=0) :
    single k false=bed 0 := by
  funext j
  by_cases e : j=reach k
  · rw [single,if_pos e,e,bed,bit.same (j:=84) (by unfold reach;omega)]
    decide
  exact if_neg e

theorem single.live (k : Nat) :
    single k true=shift (spark (reach k-94)) (-94) := by
  funext j
  unfold single shift spark
  by_cases e : j=reach k
  · rw [if_pos e,if_pos (by omega)]
  rw [if_neg e,if_neg (by omega)]
  apply bit.same
  omega

theorem single.signal (sync : (10*k+2)%101=0) (b : Bool) :
    Signal (single k b) (1+10*k) b := by
  cases b with
  | false =>
    rw [single.blank sync]
    have right : frame (bed 0) (1+10*k) 2=true := by
      rw [bed.row,bed,bit.same (j:=93) (by omega)]
      decide
    refine ⟨fun u _ j _ _ => by rw [bed.row],?_,right,by rw [right,Bool.true_or]⟩
    rw [bed.row,bed,bit.same (j:=92) (by omega)]
    decide
  | true =>
    rw [single.live]
    let d := reach k-94
    have h := spark.launch d (by unfold d reach;omega)
    have a := (h.right k).1
    have v := Port.Wake.Write.advance h k
    have e : d-5-9*k= -95 := by unfold d reach;omega
    rw [←add,e] at a
    rw [e] at v
    have g (i : Nat) (lt : i<5) :
        frame (shift (spark d) (-94)) (1+10*k) (↑i-1)=(17:Nat).testBit i := by
      rw [move,shift,show (↑i:Int)-1+ -94= -95+i by omega]
      exact a.2.1.1 i lt
    refine ⟨?_,g 2 (by decide),g 3 (by decide),?_⟩
    · intro t ht j lo hi
      rw [move,shift]
      cases t with
      | zero =>
        rw [origin,spark,if_neg (by unfold reach;omega)]
        apply bit.same
        omega
      | succ t =>
        rw [show t+1=1+t by omega,add,v t (by omega) _ (by omega)]
        apply bit.same
        omega
    have r := g 4 (by decide)
    change frame (shift (spark d) (-94)) (1+10*k) 3=true at r
    rw [r,Bool.or_true]

end Rule30.Rotor.Front.Pair.Compass.Ribbon
