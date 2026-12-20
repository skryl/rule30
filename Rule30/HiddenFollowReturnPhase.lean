import Rule30.HiddenFollowReturn

/-!
On a leading zero block the independent input controls a 17-tick
change in passage time. At tick 49 on the shorter route every
possible prefix belongs to the ordinary relay at phase 48. Both
routes rejoin the same relay protocol for the rest of the tape.
-/
namespace Rule30.HiddenFollow.Loop
open HiddenTile HiddenTile.Relay
open Ruler (frame)

variable {x : Row} {j : Int} {b : Bool} {t n : Nat} {w : Data}

theorem nextBlock (h : Cold x j w t) : Cold x (j-78) (Relay.tail w) t := by
  intro i hi
  rw [h _ (by omega),braid,braid,Relay.tags,Relay.tags,
    show ((i-(j-78))/26)%3=((i-j)/26)%3 by omega]
  unfold Relay.tail
  rw [show (-1-(i-(j-78))/26).toNat/3+1=(-1-(i-j)/26).toNat/3 by omega]
  rw [lane,lane,show (i-(j-78))%26=(i-j)%26 by omega]

theorem rephase (h : Cold x j w t) (e : t%17=n%17) : Cold x j w n := by
  intro i hi
  rw [h i hi,braid,braid,lane,lane,clock,clock,e]

/-- Relay.Cold.next with the clock phase and elapsed time separated. -/
theorem progress {u t k p : Nat} (h : Cold (frame x u) j a t)
    (w : Strip (frame x u) j k p) (l : 2≤k) (g : p%4=clock false t%4) :
    Cold (frame x (u+1)) j a (t+1) := by
  have u (i : Int) (hi : i<j+2) : frame x u i=braid (tags a) t (i-j) := by
    by_cases v : i<j
    · exact h i v
    have s := w.trim (m:=2) (q:=clock false t%2^2) l g
    have z := s (i-j).toNat (by omega)
    rw [show j+↑(i-j).toNat=i by omega,Nat.testBit_mod_two_pow,
      decide_eq_true (by omega),Bool.true_and] at z
    rw [z,braid,tags,if_pos (by omega),lane,show ((i-j)%26).toNat=(i-j).toNat by omega]
  intro i hi
  have e := advance (braid (tags a) 0) t (i-j)
  rw [HiddenTile.idle,HiddenTile.idle] at e
  rw [advance,u _ (by omega),u _ (by omega),u _ (by omega),e,
    show i+1-j=i-j+1 by omega,show i+2-j=i-j+2 by omega]

private theorem finish : ∀ b, ∀ i : Fin (Relay.table b 68).count,
    i.val<Relay.seam.count ∧ (Relay.table b 68).width i.val=Relay.seam.width i.val ∧
    (Relay.table b 68).value i.val=Relay.seam.value i.val := by decide +kernel

theorem complete (c : Cold x j w t) (d : (Relay.table b t).On x j) (l : t≤68) :
    Warm (frame x (68-t)) j w := by
  have path (k : Nat) (z : t+k≤68) :
      Cold (frame x k) j w (t+k) ∧ (Relay.table b (t+k)).On (frame x k) j := by
    induction k with
    | zero => rw [Ruler.origin];exact ⟨c,d⟩
    | succ k ih =>
      obtain ⟨f,i,hi,r⟩ := ih (by omega)
      have ok : (Relay.table b (t+k)).check (Relay.table b (t+k+1)) (t+k)=true :=
        Relay.verified b ⟨_,by omega⟩
      have v := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
      rw [Stage.test,Bool.and_eq_true,decide_eq_true_eq] at v
      exact ⟨progress f r v.1.1 v.1.2,Stage.sound v.2 r⟩
  obtain ⟨u,v⟩ := path (68-t) (by omega)
  rw [show t+(68-t)=68 by omega] at u v
  obtain ⟨i,l,p⟩ := v
  obtain ⟨h,g,d⟩ := finish b ⟨i,l⟩
  dsimp only at h g d
  rw [g,d] at p
  exact ⟨rephase u (by decide),i,h,p⟩

set_option maxHeartbeats 4000000 in
theorem early_ok : ∀ i : Fin 49,
    Forced.checked early i.val=true ∧
    ((early i.val).all fun r =>
      decide (2≤r.1 ∧ r.2%4=clock false (50+i.val)%4))=true := by
  decide +kernel

theorem joined : (early 49).all (fun r => [108,81,92].any fun i =>
    decide (i<(Relay.table false 48).count ∧ r.1=(Relay.table false 48).width i ∧
      r.2=(Relay.table false 48).value i))=true := by decide +kernel

theorem fast (c : Cold x j w 50) (d : Forced.On (early 0) x j) : Warm (frame x 69) j w := by
  have path := Forced.track (n:=49) d (fun i => (early_ok i).1)
  have guard (i : Nat) (l : i≤49) : Cold (frame x i) j w (50+i) := by
    induction i with
    | zero => rw [Ruler.origin];exact c
    | succ i ih =>
      obtain ⟨r,m,a⟩ := path i (by omega)
      have p := of_decide_eq_true (List.all_eq_true.mp (early_ok ⟨i,l⟩).2 r m)
      exact progress (ih (by omega)) a p.1 p.2
  have h := rephase (guard 49 (by decide)) (n:=48) (by decide)
  obtain ⟨r,m,a⟩ := path 49 (by decide)
  obtain ⟨i,_,z⟩ := List.any_eq_true.mp (List.all_eq_true.mp joined r m)
  have e := of_decide_eq_true z
  have q : (Relay.table false 48).On (frame x 49) j := by
    refine ⟨i,e.1,?_⟩
    rwa [←e.2.1,←e.2.2]
  have f := complete h q (by decide)
  rw [←Ruler.add] at f
  exact f

end Rule30.HiddenFollow.Loop
