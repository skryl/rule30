import Rule30.MovingReelSparkRegister

/-!
Strengthen the nine-site mask at the previously written port.
Eleven cells are enough to retain the exact six required for a
single-site diagnostic under every eastern continuation.
-/
namespace Rule30.MovingReel.Spark
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Center.Reverse (word short)
open Cancel.Feedback

def belt : Nat → List Nat
  | 0 => [170,298,426,554,682,938,1066,1194,1322,1450,1578,1706,1962]
  | 1 => [171,427,683,875,1003,1195,1451,1515,1643,1707,1899,1963,2027]
  | 2 => [41,169,297,425,681,937,1065,1193,1321,1449,1705,1961]
  | 3 => [110,174,430,686,1006,1134,1198,1454,1518,1646,1710,1966,2030]
  | 4 => [35,163,419,675,931,1059,1187,1443,1699,1955]
  | 5 => [116,180,436,692,1140,1204,1460,1652,1716,1972]
  | 6 => [151,407,663,919,1175,1431,1687,1943]
  | 7 => [241,497,753,1265,1521,1777,2033]
  | 8 => [26,282,538,1050,1306,1562,1818]
  | 9 => [42,426,810,938,1066,1450,1578,1834,1962]
  | _ => [106,170,490,682,874,1130,1194,1514,1642,1706]

def update (i w : Nat) := slide 11 ((bit (251+39*↑i)).toNat+2*w)
def Full (z : Row) (n : Nat) := word z 6 11∈belt (n%11)

private theorem checked (i : Fin 11) : ∀w∈belt i.val,
    update i.val w∈belt ((i.val+1)%11) ∧
    update i.val (w+2^11)∈belt ((i.val+1)%11) := by
  decide +revert +kernel

theorem Full.next {z : Row} {n : Nat} (h : Full z n)
    (l : z 5=bit (251+39*↑(n%11:Nat))) : Full (step z) (n+1) := by
  have g := checked ⟨n%11,by omega⟩ _ h
  rw [Full,show (6:Int)=5+1 by decide,slide_word,
    show word z 5 (11+2)=(z 5).toNat+2*word z 6 12 from rfl,l,
    show (n+1)%11=(n%11+1)%11 by omega]
  rcases extend z 6 11 with e|e
  · rw [e];exact g.1
  rw [e];exact g.2

theorem beltRun (n : Nat) : Full (run (target true) n) n := by
  induction n with
  | zero => unfold Full;decide +kernel
  | succ n ih =>
    apply ih.next
    have f : Cancel.Held (target true) 6 := ⟨wall_base _,by decide +kernel⟩
    rw [(heldAfter f (by decide) n).1 _ (by decide)]
    apply Rotor.Front.Pair.Compass.Queue.Flare.same
    unfold Cancel.color
    omega

theorem stableWord {n : Nat} (l : n%11=0) {j : Int} (a : 6≤j) (b : j≤11) :
    run (target true) n j=(42:Nat).testBit (j-6).toNat := by
  have f := beltRun n
  rw [Full,l] at f
  have q := (by decide +kernel : ∀w∈belt 0,∀k : Fin 6,w.testBit k.val=(42:Nat).testBit k.val)
    _ f ⟨(j-6).toNat,by omega⟩
  dsimp only at q
  rw [Center.word_bit _ _ (by omega),show (6:Int)+↑(j-6).toNat=j by omega] at q
  exact q

end Rule30.MovingReel.Spark
