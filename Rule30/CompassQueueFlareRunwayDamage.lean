import Rule30.CompassQueueFlareRunwayError

/-! The edit on the missed command leaves the later child-site
bit unchanged. A higher part of the moving band has changed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
open Watched.Control.Motion.Vault.Ray (walk)
open Fast (Top Clock)
open Ruler (frame)

def attempt (s : Tape) (d j t : Nat) :=
  fun i : Int => Duet.edit (start s) d ↑j t (i+↑t)

theorem drift (s : Tape) {d j t : Nat} {i : Int} (h : d≤t) (p : ↑j=i+↑d) :
    Rightmost (attempt s d j t) (frame (start s) t) i := by
  have q : Rightmost (Copy.flip (run (start s) d) ↑j) (run (start s) d) ↑j := by
    constructor
    · rw [Copy.flip,if_pos rfl];simp
    intro k l
    rw [Copy.flip,if_neg (by omega)]
  have f := q.after (t-d)
  rw [←run_add,Nat.add_sub_of_le h,show (↑j:Int)+↑(t-d:Nat)=i+↑t by omega] at f
  constructor
  · rw [attempt,Duet.edit,if_neg (by omega)]
    exact f.1
  intro k l
  rw [attempt,Duet.edit,if_neg (by omega)]
  exact f.2 _ (by omega)

theorem trajectory (s : Tape) (d i t : Nat) (h : d≤t) :
    Top (attempt s d (42+i+d) t) 42 (walk (walk (bits s) d ^^^ 2^i) (t-d)) := by
  have a := (Tag.changed (upper s) d i).run (t-d)
  intro k
  have p := a k
  rw [frame,show (42:Int)+↑d+↑i=↑(42+i+d:Nat) by omega,
    show (42:Int)+↑d+↑k+↑(t-d:Nat)=42+↑k+↑t by omega] at p
  rw [attempt,Duet.edit,if_neg (by omega)]
  exact p

def changed := walk (walk (bits branch) 770 ^^^ 2^24) 6320

set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
theorem twoBits : changed.testBit 22=true ∧ changed.testBit 8=false ∧
    (walk (bits branch) 7090).testBit 8=false := by decide +kernel

theorem retained :
    Duet.edit (start branch) 770 836 7090 7140=false ∧
    run (start branch) 7090 7140=false := by
  exact ⟨(trajectory branch 770 24 7090 (by decide) 8).trans twoBits.2.1,
    ((upper branch).run 7090 8).trans twoBits.2.2⟩

theorem notFour (u : List Bool) :
    q.parse (attempt branch 770 836 7090) 4 (true::u)≠true := by
  have h : q.tap 6=63 := q.locate ((upper branch).higher 21) 6 (by
    rw [show q.P=2 from rfl];decide +kernel)
  have e : (q.E+9)%2^6=launch 4 (true::u)%2^6 := by
    rw [Key.digits 4 (true::u)]
    rfl
  intro p
  have v := compare p (by unfold Fast.precision;omega) e 64
    (by rw [h];decide) (by change (64:Int)≤77;decide)
  have y : attempt branch 770 836 7090 64=true :=
    (trajectory branch 770 24 7090 (by decide) 22).trans twoBits.1
  have z : q.row 9 64=false := ((upper branch).run 18 22).trans (by decide +kernel)
  rw [y,z] at v
  exact Bool.false_ne_true v.symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
