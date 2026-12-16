import Rule30.CompassGrowthCounterRacePairTagShiftColumnNineAlarm

/-!
A short suffix of the dying column still occurs on the marked
control right up to the tick before the four-one alarm. Thus
a fixed sliding alarm gains no time by going from four through
seven bits. Eight bits attain the earliest possible report.

Even the whole infinite continuing column cannot reconstruct
the size of the pending tape. The same marker with larger
eastern inputs gives exactly the same stream.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Column

variable {n m k t i : Nat}

theorem early_marker (h : k≤n) (l : i≤16) :
    earlier (extra n k) i=cyclic (92+i) := by
  rw [earlier,extra_row h]
  change line (wet n k) (92+i)=_
  rw [(marker h).pre _ (by unfold change;omega),beforeTurn,if_neg (by unfold change;omega)]
  exact (prior_bit (marker h).start (by unfold change;omega)).symm

theorem imitation (h : k≤n) (l : i≤8) :
    earlier (finite n) (close n+2+i)=earlier (extra n k) (changeTick k-9+i) := by
  rw [earlier,earlier,finite_row,extra_row h]
  change line (dry n) (92+(close n+2+i))=line (wet n k) (92+(changeTick k-9+i))
  have a : 93+changeTick k=change (k+1) := (switch_date k).2.trans (switch_date k).1
  have b : 9≤changeTick k := by unfold changeTick opening block;omega
  rw [show 92+(close n+2+i)=Scan.Early.endAt n+(6+i) by
      unfold close block Scan.Early.endAt amount;omega,
    final_bits (by omega),(marker h).pre _ (by omega),
    show change (k+1)-(92+(changeTick k-9+i))=10-i by omega]
  exact (by decide +kernel : ∀v : Fin 9,
    finalWord (6+v.val)=beforeTurn .marker (10-v.val)) ⟨i,by omega⟩

theorem seven_seen (h : k≤n) (l : t+6<close n+11) :
    ∃u,sevenBack (earlier (finite n)) t=sevenBack (earlier (extra n k)) u := by
  by_cases e : t<close n+2
  · refine ⟨t%11,?_⟩
    funext j
    have b := j.isLt
    rw [sevenBack,sevenBack,unmoved (by omega),early_marker h (by omega),cyclic,cyclic]
    apply Queue.Flare.same;omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
  refine ⟨changeTick k-9+d,?_⟩
  funext j
  have b := j.isLt
  rw [sevenBack,sevenBack,Nat.add_assoc _ d,Nat.add_assoc _ d]
  exact imitation h (by omega)

theorem no_gain (h : k≤n) (p : (Fin 7 → Bool) → Prop)
    (safe : ∀u,¬p (sevenBack (earlier (extra n k)) u))
    (b : p (sevenBack (earlier (finite n)) t)) : close n+11≤t+6 := by
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨u,e⟩ := seven_seen h l
  rw [e] at b
  exact safe u b

theorem shared (h : k≤n) (g : k≤m) : earlier (extra n k)=earlier (extra m k) := by
  have a := (stable_mark h).unique (stable_mark g)
  funext t
  rw [earlier,earlier,extra_row h,extra_row g]
  exact congrFun a (92+t)

theorem multiplicity (h : k≤n) (d : Nat) :
    let j := 4*block k
    let u := (source (extra n k) j).tape
    let v := (source (extra (n+d) k) j).tape
    earlier (extra n k)=earlier (extra (n+d) k) ∧ v.length=u.length+52*d := by
  refine ⟨shared h (by omega),?_⟩
  dsimp only
  rw [arrive,arrive,cfg,cfg]
  simp [turn,full,width,block]
  <;> omega

theorem no_length (k : Nat) (p : Signal → Nat) :
    ¬∀n,k≤n → p (earlier (extra n k))=(source (extra n k) (4*block k)).tape.length := by
  intro e
  obtain ⟨a,b⟩ := multiplicity (Nat.le_refl k) 1
  have z := e k (Nat.le_refl k)
  rw [a,e (k+1) (by omega),b] at z
  omega

end Column

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
