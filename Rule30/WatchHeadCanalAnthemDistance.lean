import Rule30.WatchHeadCanalAnthemSource
import Rule30.WatchHeadCanalEast

/-! Every data tap at every subsequent launch lies strictly east
of a fixed boundary. The bound includes the entire growing tape
and allows for the possible western drift of its last tap. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem

variable (n : Nat)

theorem tail : East.Tail (sender n true).x (site n) 533 := by
  refine ⟨by decide,?_⟩
  intro i h
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=site n-↑j := ⟨(site n-i).toNat,by omega⟩
  change board n true _=board n true _
  rw [show site n-↑j-↑(533:Nat)=site n-↑(j+533:Nat) by omega,
    base,base,←Canal.period,show (j+533)%533=j%533 by omega,Canal.period]

private theorem ones (l : Nat) : Binary.body (List.replicate l true)+2=2^(l+1) := by
  induction l with
  | zero => decide
  | succ i h =>
    rw [List.replicate_succ,Binary.body,Bool.toNat_true,Nat.pow_succ 2 (i+1)]
    omega

theorem launch (k : Nat) :
    2*age k+18=8*2^(k+(word k).length)+2*2^k := by
  have e := (Binary.reaches (c:=sender 0 true) (w:=[true]) rfl (live k)).2.1
  rw [show (Flare.Focus.Path.state program [true] k).tape=word k from
    congrArg CTS.Config.tape (exactTape k)] at e
  change 9+age k=2^k*(2*Binary.body (word k)+5) at e
  have u : 2*Binary.body (word k)+5=4*2^(word k).length+1 := by
    have z := ones (k/2+1)
    rw [Nat.pow_succ] at z
    rw [word,List.length_replicate]
    omega
  rw [u,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm,←Nat.pow_add] at e
  omega

theorem longRay (k : Nat) (h : 5≤k) :
    site n+520 < (sender n true).tap (k+(word k).length)+↑(2*age k:Nat) := by
  have a := (tail n).tap (k+(word k).length)
  rw [show (sender n true).P=2 from rfl] at a
  have p : 2^8≤2^(k+(word k).length) := Nat.pow_le_pow_right (by decide)
    (by rw [word,List.length_replicate];omega)
  have q : 2^5≤2^k := Nat.pow_le_pow_right (by decide) h
  have g := launch k
  omega

theorem outside (k j : Nat) (h : 4≤k) (l : j≤k+(word k).length) :
    1038≤2*age k ∧ site n+520<(sender n true).tap j+↑(2*age k:Nat) := by
  have u : (sender n true).tap (k+(word k).length)≤(sender n true).tap j := by
    rcases Nat.lt_or_eq_of_le l with a|a
    · exact Int.le_of_lt ((sender n true).decreasing a)
    rw [a];exact Int.le_refl _
  rcases Nat.eq_or_lt_of_le h with rfl|g
  · rw [show 4+(word 4).length=7 by decide,
      atTap n true 7 31 (by decide +kernel)] at u
    rw [launchTimes.2.2.2.2]
    omega
  have p := longRay n k g
  have q := Binary.earlier (loaded n true) (w:=[true]) rfl (live k) g
  change age 4<age k at q
  rw [launchTimes.2.2.2.2] at q
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
