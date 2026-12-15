import Rule30.QuickStopShelfCut
import Rule30.CompassQueueBinaryEdge

/-! On the edited orbit the original inner calibration rejects
all parses at the corresponding mark. In contrast, a fresh
calibration on the changed initial row can select a later mark. -/
namespace Rule30.Quick.Stop.Free.Port.Shelf
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fast (Clock Top)
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)

def post (s : Tape) (d e : Nat) : Row := fun i =>
  Flare.Retry.Anchor.Duet.edit (start s) d (54+↑e+↑d) d (i+↑d)

def Reject (s : Tape) (d e : Nat) :=
  ∀ k w,Binary.parse (inner s) 2 (post s d e) k w≠true

private theorem flipFrame (s : Tape) (d e : Nat) :
    post s d e=Flare.Copy.flip (frame (start s) d) (54+↑e) := by
  funext i
  rw [post,Flare.Retry.Anchor.Duet.edit,if_neg (by omega),Nat.sub_self,run,
    Flare.Copy.flip,Flare.Copy.flip,frame]
  by_cases b : i=54+↑e
  · subst i;rw [if_pos rfl,if_pos rfl]
  rw [if_neg (by omega),if_neg b]

private theorem top (s : Tape) (d e : Nat) :
    Top (Flare.Copy.flip ((inner s).row d) (54+↑e)) 54 (walk (word s.h) d ^^^ 2^e) := by
  intro i
  have f := (upper s.h).run d i
  rw [Flare.Copy.flip,Clock.row,show (inner s).P=1 from rfl,Nat.one_mul,
    show (inner s).x=template s.h from rfl,f,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases w : i=e
  · subst i
    rw [if_pos rfl,decide_eq_true rfl,Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]
private theorem edge {x y : Row} {u v : Nat} {a : Int}
    (f : Top x a u) (g : Top y a v) (h : u=v ^^^ 1) : Rightmost x y a := by
  constructor
  · have p := f 0
    have q := g 0
    rw [h,Nat.testBit_xor,Int.natCast_zero,Int.add_zero] at p
    rw [Int.natCast_zero,Int.add_zero] at q
    rw [p,q]
    cases v.testBit 0 <;> decide
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=a+↑j := ⟨(i-a).toNat,by omega⟩
  rw [f j,g j,h,Nat.testBit_xor,show (1:Nat).testBit j=false from
    Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (by omega : 1≤j) Nat.lt_two_pow_self),
    Bool.xor_false]

private theorem enough (s : Tape) (r : Nat) (l : r≤8) :
    r<0+(Binary.capacity (inner s) 2 0+3) := by
  have m : 5≤(tape s).length := by rw [tape,List.length_append];unfold lead;simp
  have u := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) m) (Binary.bounds (tape s)).1
  have g : 64≤(inner s).E := by
    change 64≤Binary.age 0 (tape s)
    rw [Binary.age,Nat.pow_zero,Nat.one_mul];omega
  have p : 6≤(inner s).E.log2 := (Nat.le_log2 (by omega)).mpr g
  unfold Binary.capacity;omega

private theorem deny {s : Tape} {d e : Nat} (n r j a b : Nat) (p : d≤45)
    (h : (walk (word s.h) d ^^^ 2^e)>>>j=(walk (word s.h) n>>>j) ^^^ 1)
    (f : walk (word s.h>>>a) (2^r)=(word s.h>>>a) ^^^ 1)
    (g : walk (word s.h>>>b) (2^(r+1))=(word s.h>>>b) ^^^ 1)
    (l : b<j ∧ j<a) (m : r≤8) : Reject s d e := by
  have v : (inner s).row n=frame (template s.h) n := by
    rw [Fast.Clock.row,show (inner s).P=1 from rfl,Nat.one_mul];rfl
  let y := Flare.Copy.flip ((inner s).row d) (54+↑e)
  have u : Binary.Broken (inner s) y n r (54+↑j) := by
    refine ⟨?_,?_,?_⟩
    · rw [v]
      exact edge ((top s d e).higher j) (((upper s.h).run n).higher j) h
    · rw [(inner s).locate ((upper s.h).higher b) (r+1)
        (by rw [show (inner s).P=1 from rfl,Nat.one_mul];exact g)]
      omega
    rw [(inner s).locate ((upper s.h).higher a) r
      (by rw [show (inner s).P=1 from rfl,Nat.one_mul];exact f)]
    omega
  have w : ∀ i≤(inner s).d,post s d e i=y i := by
    intro i hi
    rw [show (inner s).d=90 from rfl] at hi
    unfold y
    rw [flipFrame,Flare.Copy.flip,Flare.Copy.flip,close s d (by omega) i (by omega)]
  exact fun k t z => Binary.reject u (Nat.one_dvd _) (enough s r m) k t ((transfer w k t).mp z)

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem reject (w : Word) :
    (∀ b c,Reject ⟨⟨true,b,c⟩,w⟩ 0 33) ∧ (∀ b,Reject (second b w) 9 30) ∧
      Reject (third w) 45 27 := by
  refine ⟨?_,?_,?_⟩
  · intro b c
    cases b <;> cases c
    · refine deny 26 4 28 29 27 ?_ ?_ ?_ ?_ ?_ ?_
      all_goals try dsimp only
      all_goals decide +kernel
    · refine deny 26 4 28 29 27 ?_ ?_ ?_ ?_ ?_ ?_
      all_goals try dsimp only
      all_goals decide +kernel
    · refine deny 122 7 22 23 21 ?_ ?_ ?_ ?_ ?_ ?_
      all_goals try dsimp only
      all_goals decide +kernel
    refine deny 58 5 26 27 24 ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try dsimp only
    all_goals decide +kernel
  · intro b
    refine deny 17 5 25 27 24 ?_ ?_ ?_ ?_ ?_ ?_
    all_goals cases b
    all_goals try dsimp only [second]
    all_goals decide +kernel
  refine deny 13 5 26 27 24 ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try dsimp only [third]
  all_goals decide +kernel

end Rule30.Quick.Stop.Free.Port.Shelf
