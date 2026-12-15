import Rule30.TwoFiveVelocityPulse

/-! The adjacent physical register counts the elapsed passes
modulo four. The arrival pulse then adds one to that register.
Both the zero and positive paths obey the same arithmetic. -/
namespace Rule30.Two.Feedback.Five.Arrival
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.DoubleTape
open Receiver.Socket.Transfer (value)
open Direction (prepared Timer rawPair)
open Packet Plan.Packed
open Ruler (frame)

variable {x : Row} {n i : Nat}

private def dummy (x : Row) : Row :=
  fun j => if j<184 then inlet x j else Direction.loadCount 0 false true false j

private def still (x : Row) : Row :=
  fun j => if j<184 then inlet x j else prepared false true false j

private theorem agree (a : Tap x false true false) (r : Record 0 x) (t : Nat)
    (ht : t≤5910) (j : Int) (hi : j<201) :
    frame (inlet x) t j=frame (still x) t j := by
  induction t generalizing j with
  | zero =>
    rw [Ruler.origin,Ruler.origin,still]
    split
    · rfl
    exact a.input _ (by omega) hi
  | succ t ih =>
    have prev (k : Int) (top : k≤202) :
        frame (inlet x) t k=frame (still x) t k := by
      by_cases lo : k<201
      · exact ih (by omega) _ lo
      rw [a.arrives r _ (by omega) _ (by omega) top,if_neg (by omega)]
      exact (Ruler.same (a:=184) (x:=still x) (y:=prepared false true false)
        (fun i h => if_neg (by omega)) _ _ (by omega)).symm
    rw [Ruler.add,Ruler.add,Rotor.tick,Rotor.tick,prev _ (by omega),
      prev _ (by omega),prev _ (by omega)]

private theorem clock (x : Row) : Timer (dummy x) 0 false true false :=
  Timer.load _ _ _ _ _

theorem Tap.low (a : Tap x false true false) (r : Record 0 x)
    (j : Int) (hi : j<184) : frame (inlet x) 5910 j=frame (dummy x) 5910 j := by
  have e (i : Int) (lo : -1≤i) :
      shift (still x) 201 i=shift (prepared false true false) 201 i := if_neg (by omega)
  have g := prepared.edge false true false
  have top : Rightmost (shift (still x) 201) (stock 820) (-1) :=
    ⟨by rw [e _ (by decide)];exact g.1,fun k hk => (e k (by omega)).trans (g.2 _ hk)⟩
  have lower (k : Int) (hk : k<201) : dummy x k=still x k := by
    by_cases lt : k<184
    · exact (if_pos lt).trans (if_pos lt).symm
    exact ((clock x).2 k (by omega) hk).trans (if_neg lt).symm
  rw [agree a r _ (by omega) _ (by omega),show 5910=5909+1 by decide,
    Ruler.add,Ruler.add]
  apply light_cone
  intro k lo up
  exact ((clock x).1.sameLower top lower 5909 (by unfold Direction.count;omega) k
    (by omega)).symm

private def input (d : Nat) := join 1 2 d (word false true false)

private theorem table (d : Fin 4) (s : Fin 32) :
    let w := Packet.evolve (join 1 21 (input d.val) s.val) 12
    rawPair (w.testBit 1) (w.testBit 0)=
      (rawPair (d.val.testBit 1) (d.val.testBit 0)+1)%4 := by
  decide +revert

theorem write (a : Has x 184 19 (word false true false)) :
    value (frame x 12)=(value x+1)%4 := by
  let d := Center.Reverse.word x 182 2
  let s := Center.Reverse.word x 203 5
  have hd : d<4 := Center.Reverse.short ..
  have hs : s<32 := Center.Reverse.short ..
  have f : Has x 182 2 d := fun _ hi => Center.word_bit _ _ hi
  have g : Has x 203 5 s := fun _ hi => Center.word_bit _ _ hi
  have e := ((f.append a).append g).after (m:=2) 12 (by decide)
  have b := e 1 (by decide)
  have c := e 0 (by decide)
  have m := f 1 (by decide)
  have l := f 0 (by decide)
  change _=frame x 12 183 at b
  change _=frame x 12 182 at c
  change _=x 183 at m
  change _=x 182 at l
  rw [value,value,←b,←c,←m,←l]
  exact table ⟨d,hd⟩ ⟨s,hs⟩

theorem Tap.zero (a : Tap x false true false) (r : Record 0 x) :
    value (frame (inlet x) 5922)=(value (inlet x)+1)%4 := by
  obtain ⟨b,c⟩ := Receiver.Socket.Transfer.reset (clock x)
  have z := write (a.gate r)
  rw [←Ruler.add] at z
  rw [show 5922=5910+12 by decide,z,value,
    a.low r _ (by decide),a.low r _ (by decide),b,c]
  rfl

theorem Tap.residue (a : Tap x false true false) (r : Record (size n) x)
    (hi : i≤n) :
    let y := frame (inlet x) (129280*i)
    let d := value (inlet x)
    value y=(d+3*i)%4 ∧
      value (frame y 5922)=(d+3*i+(decide (i=n)).toNat)%4 := by
  dsimp only
  cases n with
  | zero =>
    rw [show i=0 by omega,Nat.mul_zero,Ruler.origin,a.zero r]
    have h : value (inlet x)<4 := by
      rw [value,rawPair];cases inlet x 182 <;> cases inlet x 183 <;> decide
    simp [Nat.mod_eq_of_lt h]
  | succ n =>
    have h := a.timer r
    have low := Receiver.Socket.Transfer.countdown h i hi
    obtain ⟨_,hit,_,new,_⟩ := Receiver.Socket.Transfer.unit (h.remaining hi)
    rw [hit,low,show decide (n+1-i=0)=decide (i=n+1) by
      exact decide_eq_decide.mpr (by omega)] at new
    exact ⟨low,new.trans (by omega)⟩

end Rule30.Two.Feedback.Five.Arrival
