import Rule30.HiddenFollowLoopTag

/-!
A constant-size, constant-offset gate identifier on each ordinary
row of the cycle. Idle rows always decode to eleven, outside the
instruction range.
-/
namespace Rule30.HiddenFollow.Loop
open HiddenTile HiddenTile.Relay
open Ruler (frame)

def Shows (x : Row) (j : Int) (i : Nat) :=
  ∃ p, p<32768 ∧ Strip x (j+4) 15 p ∧ decode p=i

variable {x : Row} {j : Int} {a : Data} {t i k : Nat}

theorem Shows.unique (h : Shows x j i) (z : Shows x j k) : i=k := by
  obtain ⟨p,l,r,e⟩ := h
  obtain ⟨q,m,s,f⟩ := z
  suffices w : p=q by rw [←e,←f,w]
  apply Nat.eq_of_testBit_eq
  intro u
  by_cases b : u<15
  · rw [←r _ b,←s _ b]
  have d : 32768≤2^u := Nat.pow_le_pow_right (n:=2) (by decide) (show 15≤u by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l d),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le m d)]

theorem identified (h : Warm (frame x t) j a) (l : i<11) :
    Shows (run x (t+phase i)) (line j i+↑(t+phase i)) i := by
  obtain ⟨q,m,w⟩ := (h.strip (phase i) (timing ⟨_,l⟩).1).2
  obtain ⟨r,_,_,b⟩ := symbols (a 0) ⟨i,l⟩
  obtain ⟨d,e⟩ := b ⟨q,m⟩
  dsimp only at r d e
  rw [←Ruler.add] at w
  have z := cone w (offset i) 15 d
  refine ⟨_,Nat.mod_lt _ (by decide),?_,e⟩
  intro u g
  have v := z u g
  rw [frame,show j-78+↑(offset i)+↑u+↑(t+phase i)=
    line j i+↑(t+phase i)+4+↑u by unfold line;omega] at v
  exact v

private theorem full (f : Int → Bool) (u : Nat) (k : Int) :
    Strip (braid f u) (26*k) 26 (clock (f k) u) := by
  intro i l
  rw [braid,lane,show (26*k+↑i)/26=k by omega,show ((26*k+↑i)%26).toNat=i by omega]

theorem idle (f : Int → Bool) (t : Nat) (j : Int) : Shows (braid f t) j 11 := by
  let k := (j+4)/26
  let u := ((j+4)%26).toNat
  have low : ∀ b, ∀ t : Fin 17, clock b t.val<2^26 := by decide +kernel
  have d : clock (f k) t<2^26 := by
    simpa only [clock_mod] using low (f k) ⟨t%17,by omega⟩
  have z := full f t k
  rw [show 26*k=26*(k+1)-↑(26:Nat) by omega] at z
  have p := Pace.join z (full f t (k+1)) d
  have b := cone p u 15 (by unfold u;omega)
  rw [show 26*(k+1)-↑(26:Nat)+↑u=j+4 by unfold k u;omega] at b
  refine ⟨_,Nat.mod_lt _ (by decide),b,?_⟩
  have a := idle_codes (f k) (f (k+1)) ⟨t%17,by omega⟩ ⟨u,by unfold u;omega⟩
  simpa only [clock_mod] using a

end Rule30.HiddenFollow.Loop
