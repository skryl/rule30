import Rule30.TagRelayApexReset
import Rule30.TagRelayApexTagRun

/-! The stationary empty indication on a visit also controls all
later empty indications. A single forced high on any live visit
yields the empty label with the entire remaining program unchanged. -/
namespace Rule30.TagRelay.Apex.Tag.Reset
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Apex.Reset (write)

variable {x y : Row} {i : Nibble} {n k t : Nat}

def localRow (x : Row) (n : Nat) := run x (visit*n)
def change (x : Row) (n : Nat) := write (localRow x n)
def restart (x : Row) (n : Nat) := run (change x n) 15265

theorem single (g : Prepared x i) (n : Nat) (j : Int) :
    change x n j≠run x (visit*n+2115) j ↔ j=sensor ∧ reaches i n≠[] := by
  rw [change,localRow,run_add,ne_eq,ne_eq,←empty]
  exact Apex.Reset.single (r:=reader)
    (y:=(step n).west (carry spins (Stream.tape program (n+1)))) (ready g n) (far spins) _

theorem burst (g : Prepared x i) (p : reaches i n≠[]) (l : t<47) :
    run (change x n) t sensor=Apex.Reset.burst.testBit t := by
  have a : Corridor (start (localRow x n)) (distance spins) (position i n) :=
    routed (r:=reader) (y:=(step n).west (carry spins (Stream.tape program (n+1))))
      (ready g n) (far spins)
  have u := Apex.Reset.column a.sent (t:=t) (fun h => p ((empty i n).mp h))
    (by change -13861≤_;omega)
  rw [if_pos l,Apex.Reset.coordinates,Ruler.frame,Fir.view_run,Fir.view,
    show (808:Int)+(-1692-↑t+↑t)=sensor by unfold sensor;omega] at u
  exact u

theorem message (g : Prepared x i) (n : Nat) :
    Rule30.Packet.Has (run (change x n) 14877) 165 38 (Apex.message 5) := by
  have a := Apex.Reset.message_at (y:=(step n).west (carry spins (Stream.tape program (n+1))))
    (ready g n) (far spins)
  rw [show 1407+10*distance spins=14877 by decide,show (distance spins:Int)-1182=165 by decide] at a
  intro j l
  simpa only [Fir.view,Int.zero_add] using a.2 j l

theorem returned (g : Prepared x i) (n : Nat) :
    Ready (restart x n) (Stream.tape program (n+1)) 5 := by
  have a := Apex.Reset.returned (step n) (k:=spins) (y:=Stream.tape program (n+1)) (ready g n)
  have e : Holly.Home.Sixteen.phase ((step n).state 5) spins=5 := by
    unfold step
    split <;> decide +kernel
  rw [e,show Apex.Reset.remaining spins=15265 by decide] at a
  exact a

private theorem advance (a : Ready y (Stream.tape program n) 5) :
    Ready (run y visit) (Stream.tape program (n+1)) 5 := by
  have h : Ready y ((program n).tape (Stream.tape program (n+1))) 5 :=
    ⟨a.base.trans (Stream.installed program n),a.word⟩
  have e : (program n).state 5=5 := by
    unfold program step
    split <;> decide +kernel
  have u := (program n).send h
  rw [e] at u
  exact u

theorem future (g : Prepared x i) (n k : Nat) :
    Ready (run (restart x n) (visit*k)) (Stream.tape program (n+1+k)) 5 := by
  induction k with
  | zero => rw [Nat.mul_zero,run];exact returned g n
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact advance ih

private theorem frame (g : Prepared x i) (n k : Nat) :
    Beacon.Frame false (run (restart x n) (visit*k)) visit 5 := by
  have a := future g n k
  exact regular (n+1+k) (y:=Stream.tape program (n+1+k+1))
    ⟨a.base.trans (Stream.installed program (n+1+k)),a.word⟩

theorem feedback (g : Prepared x i) (n k : Nat) :
    run (change x n) (17380*(k+1)) sensor=true := by
  have a := future g n k
  have h := (audible (n+1+k)).2.1 (x:=run (restart x n) (visit*k)) (i:=5)
    (y:=Stream.tape program (n+1+k+1)) ⟨a.base.trans (Stream.installed program _),a.word⟩
  rwa [restart,←run_add,←run_add,show 15265+(visit*k+2115)=17380*(k+1) by unfold visit;omega] at h

theorem detected (g : Prepared x i) (n : Nat) (dense : Bool) (t : Nat) :
    Beacon.found false dense (restart x n) t ↔ ∃k,t=17380*k+2109 := by
  have u (k s : Nat) (l : s<visit) :
      Beacon.found false dense (restart x n) (visit*k+s) ↔ s=2109 := by
    have b := (frame g n (k+1)).blank
    rw [Nat.mul_succ,run_add] at b
    rw [Beacon.shift,(frame g n k).exact b _ l]
    simp
  constructor
  · intro h
    have e := Nat.div_add_mod t visit
    have l : t%visit<visit := Nat.mod_lt t (by decide)
    have a := (u (t/visit) _ l).mp (by rwa [e])
    rw [a] at e
    exact ⟨_,e.symm⟩
  rintro ⟨k,rfl⟩
  exact (u k 2109 (by decide)).mpr rfl

end Rule30.TagRelay.Apex.Tag.Reset
