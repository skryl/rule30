import Rule30.HiddenTileCascade

/-!
Three independent hidden labels. The upper sender and the middle
tile generate the sum. This sum is tested in making a new bit at
site −2, which gates the third input at site −4.
-/
namespace Rule30.HiddenTile.Cascade
open Ruler (frame)
open Phase (start port transit)

def labels (b c : Bool) : Int → Bool := fun q =>
  if q= -1 then b else if q= -2 then c else false

def seed (n : Nat) (a b c : Bool) : Row := fun i =>
  if i<port n then braid (labels b c) 0 (i-port n) else Phase.source (start n) a i

variable {a b c : Bool} {n : Nat}

theorem installed (a b c : Bool) (n : Nat) : Phase.Installed (seed n a b c) n a b := by
  refine ⟨⟨_,Phase.loaded _ _,?_⟩,?_⟩
  · intro i hi
    rw [seed,if_neg (by omega)]
  intro i lo hi
  rw [seed,if_pos hi,braid,braid,labels,Station.labels,if_pos (by omega),
    decide_eq_true (by omega),Bool.and_true]

theorem high (n : Nat) (a b c : Bool) (t : Nat) (i : Int) (hi : port n≤i) :
    frame (seed n a b c) t i=frame (Phase.source (start n) a) t i := by
  apply Ruler.same (a:=port n) _ t i hi
  intro j hj
  rw [seed,if_neg (by omega)]

theorem stored (n : Nat) (a b c : Bool) {t : Nat} (ht : t≤transit n+9) :
    ∀ i<port n, frame (seed n a b c) t i=braid (labels b c) t (i-port n) := by
  induction t with
  | zero =>
    intro i hi
    rw [Ruler.origin,seed,if_pos hi]
  | succ t ih =>
    have u (i : Int) (hi : i<port n+2) :
        frame (seed n a b c) t i=braid (labels b c) t (i-port n) := by
      by_cases v : i<port n
      · exact ih (by omega) i v
      have e : port n≤i := by omega
      rw [high _ _ _ _ _ _ e,Phase.pair (Phase.loaded _ _) n (by omega) i e hi,
        braid,labels,if_neg (by omega),if_neg (by omega)]
      rfl
    intro i hi
    have w := advance (braid (labels b c) 0) t (i-port n)
    rw [idle,idle] at w
    rw [advance,u i (by omega),u (i+1) (by omega),u (i+2) (by omega),
      show i+1-port n=i-port n+1 by omega,show i+2-port n=i-port n+2 by omega,w]

theorem extraBit (n : Nat) (b c : Bool) :
    frame (seed n true b c) (transit n+9) (port n+4)=true := by
  rw [high _ _ _ _ _ _ (by omega)]
  have h := Phase.arrive (Phase.loaded (start n) true) n
  obtain ⟨i,hi,g⟩ := (h.strip 26 (by decide)).2
  have z : ∀ j : Fin (stage 26).count, 56<(stage 26).width j.val ∧
      ((stage 26).value j.val).testBit 56=true := by decide +kernel
  have e := (g 56 (z ⟨i,hi⟩).1).trans (z ⟨i,hi⟩).2
  rw [←Ruler.add,show delay true+68*Phase.rounds true n+26=transit n+9 by
    rw [(Phase.plan true n (start n)).1];rfl,
    show Phase.lip (start n) n+Phase.offset true-78+↑(56:Nat)=port n+4 by
      unfold port Phase.offset;simp;omega] at e
  exact e

def three (u v w : Bool) : Fin 8 :=
  ⟨u.toNat+2*v.toNat+4*w.toNat,by cases u <;> cases v <;> cases w <;> decide⟩

theorem low : ∀ a b c, ∀ z : Fin 8, ∀ i : Fin 28,
    (raw a b c z).testBit i.val=braid (labels b c) 9 (↑i.val-28) := by
  decide +kernel

theorem mid : ∀ a b c, ∀ z : Fin 8, ∀ i : Fin 4,
    (raw a b c z).testBit (28+i.val)=(Phase.header a).testBit i.val := by
  decide +kernel

theorem top : ∀ a b c u v w, (a=true → u=true) →
    (raw a b c (three u v w)).testBit 32=u ∧
    (raw a b c (three u v w)).testBit 33=v ∧
    (raw a b c (three u v w)).testBit 34=w := by
  decide +kernel

theorem contact (n : Nat) (a b c : Bool) :
    ∃ z, Strip (run (seed n a b c) (transit n+9)) (-27) 35 (raw a b c z) := by
  let y := frame (seed n a b c) (transit n+9)
  let z := three (y (port n+4)) (y (port n+5)) (y (port n+6))
  refine ⟨z,?_⟩
  intro i hi
  have place : -27+↑i=port n-28+↑i+↑(transit n+9) := by
    have := (Phase.place n).1;omega
  rw [place]
  change y (port n-28+↑i)=_
  by_cases small : i<28
  · have h := low a b c z ⟨i,small⟩
    dsimp only at h
    unfold y
    rw [stored _ _ _ _ (by omega) _ (by omega),h,show port n-28+↑i-port n=↑i-28 by omega]
    simp only [braid,lane,clock,show (transit n+9)%17=9%17 by unfold Phase.transit;omega]
  by_cases near : i<32
  · have h := mid a b c z ⟨i-28,by omega⟩
    dsimp only at h
    rw [show 28+(i-28)=i by omega] at h
    have w : Strip (frame (Phase.source (start n) a) (transit n+9)) (port n) 4
        (Phase.header a) := Phase.contact (Phase.loaded _ _) _
    unfold y
    rw [h,high _ _ _ _ _ _ (by omega),show port n-28+↑i=port n+↑(i-28) by omega,w _ (by omega)]
  have t := top a b c (y (port n+4)) (y (port n+5)) (y (port n+6)) (by
    intro h;subst a;exact extraBit n b c)
  rcases (show i=32 ∨ i=33 ∨ i=34 by omega) with h|h|h
  · rw [show port n-28+↑i=port n+4 by omega,h];exact t.1.symm
  · rw [show port n-28+↑i=port n+5 by omega,h];exact t.2.1.symm
  rw [show port n-28+↑i=port n+6 by omega,h];exact t.2.2.symm

end Rule30.HiddenTile.Cascade
